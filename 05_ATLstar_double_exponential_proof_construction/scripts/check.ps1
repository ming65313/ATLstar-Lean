[CmdletBinding()]
param([switch]$Clean)

$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'lean-env.ps1')
if (-not (Get-Command lean -ErrorAction SilentlyContinue)) {
    throw 'Lean is not installed. Install Elan first.'
}
if (-not (Get-Command lake -ErrorAction SilentlyContinue)) { throw 'Lake is not available.' }

Push-Location -LiteralPath $leanProjectDir
try {
    $versionText = (& lean --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0) { throw 'Lean version check failed.' }
    if ($versionText -notmatch ("\b" + [regex]::Escape($expectedVersion) + "(?=[,\s)])")) {
        throw "Wrong compiler version. Expected $expectedVersion; found $versionText"
    }
    $lakeVersionText = (& lake --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0) { throw 'Lake version check failed.' }
    $sources = @(Get-ChildItem -LiteralPath $leanProjectDir -Recurse -File -Filter '*.lean' |
        Where-Object { $_.FullName -notmatch '[\\/]\.lake[\\/]' } |
        Select-Object -ExpandProperty FullName)
    $forbidden = Select-String -LiteralPath $sources -Pattern '^\s*(axiom|opaque|unsafe)\b|\b(sorry|admit)\b' -Encoding utf8
    if ($forbidden) { throw ('Unexpected proof placeholder or trusted declaration: ' + ($forbidden | Out-String)) }
    $logsDir = Join-Path $atlstarRoot 'logs'
    New-Item -ItemType Directory -Path $logsDir -Force | Out-Null
    @("Checked: $(Get-Date -Format o)", $versionText, $lakeVersionText) | Set-Content -LiteralPath (Join-Path $logsDir 'toolchain.txt') -Encoding utf8
    if ($Clean) {
        & lake clean atlstaropt
        if ($LASTEXITCODE -ne 0) { throw 'lake clean failed.' }
    }
    & lake build 2>&1 | Tee-Object -FilePath (Join-Path $logsDir 'build.log')
    if ($LASTEXITCODE -ne 0) { throw 'lake build failed.' }
    & lake env lean ATLstarOptAudit.lean 2>&1 | Tee-Object -FilePath (Join-Path $logsDir 'audit.log')
    if ($LASTEXITCODE -ne 0) { throw 'The audit module failed.' }
    Write-Host 'Build and audit passed. ATLstarOptAudit checks the completed mainTheorem and its dependencies.'
} finally {
    Pop-Location
}


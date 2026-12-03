[CmdletBinding()]
param([switch]$Clean)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'lean-env.ps1')
if (-not (Get-Command lean -ErrorAction SilentlyContinue) -or
    -not (Get-Command lake -ErrorAction SilentlyContinue)) {
  throw 'Lean and Lake are required. Install Elan and run scripts/setup-lean.ps1.'
}
$logsDir = Join-Path $atlstarRoot 'logs'
New-Item -ItemType Directory -Path $logsDir -Force | Out-Null
Push-Location -LiteralPath $leanProjectDir
try {
  $versionText = (& lean --version | Out-String).Trim()
  $versionPattern = '\b' + [regex]::Escape($expectedVersion) + '(?=[,\s)])'
  if ($LASTEXITCODE -ne 0 -or $versionText -notmatch $versionPattern) {
    throw "Expected Lean $expectedVersion; found $versionText"
  }
  $lakeVersionText = (& lake --version | Out-String).Trim()
  if ($LASTEXITCODE -ne 0) { throw 'Lake version check failed.' }
  @("Checked: $(Get-Date -Format o)",$versionText,$lakeVersionText) | Set-Content -LiteralPath (Join-Path $logsDir 'toolchain.txt') -Encoding utf8
  # Audit actual trusted declarations and placeholders, not English prose in comments.
  $src = @(Get-ChildItem -LiteralPath $leanProjectDir -Recurse -File -Filter '*.lean' |
    Where-Object { $_.FullName -notmatch '[\\/]\.lake[\\/]' })
  $bad = Select-String -LiteralPath $src.FullName -Encoding utf8 -Pattern '^\s*(axiom|unsafe|opaque)\s+\w+\s*:|\bsorry\b|\badmit\b'
  if($bad) { throw ('Proof placeholder or trusted declaration: ' + ($bad | Out-String)) }
  if($Clean) { & lake clean; if($LASTEXITCODE -ne 0){throw 'lake clean failed.'} }
  & lake build 2>&1 | Tee-Object -FilePath (Join-Path $logsDir 'build.log')
  if($LASTEXITCODE -ne 0){throw 'lake build failed.'}
  & lake env lean ATLstarNonfiniteAudit.lean 2>&1 | Tee-Object -FilePath (Join-Path $logsDir 'audit.log')
  if($LASTEXITCODE -ne 0){throw 'Audit failed.'}
  if(Select-String -LiteralPath (Join-Path $logsDir 'audit.log') -Pattern 'sorryAx'){throw 'Unexpected sorryAx dependency.'}
  Write-Host 'Build and audit passed: fixed-agent and uniform ATL* non-finite axiomatizability.'
} finally { Pop-Location }

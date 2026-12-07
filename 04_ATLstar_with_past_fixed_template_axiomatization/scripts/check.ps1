[CmdletBinding()]
param([switch]$Clean)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'lean-env.ps1')
$logsDir = Join-Path $atlstarRoot 'logs'
New-Item -ItemType Directory -Path $logsDir -Force | Out-Null
Push-Location -LiteralPath $leanProjectDir
try {
  $versionText = (& lean --version | Out-String).Trim()
  if ($LASTEXITCODE -ne 0 -or $versionText -notmatch '\b4\.36\.0\b') { throw "Unexpected Lean version: $versionText" }
  $lakeVersionText = (& lake --version | Out-String).Trim()
  if ($LASTEXITCODE -ne 0) { throw 'Lake version check failed.' }
  @("Checked: $(Get-Date -Format o)",$versionText,$lakeVersionText) | Set-Content -LiteralPath (Join-Path $logsDir 'toolchain.txt') -Encoding utf8
  # Audit actual trusted declarations and placeholders, not English prose in comments.
  $src = @(Get-ChildItem -LiteralPath $leanProjectDir -File -Filter '*.lean') +
    @(Get-ChildItem -LiteralPath (Join-Path $leanProjectDir 'ATLstarPast') -Recurse -File -Filter '*.lean')
  $bad = Select-String -LiteralPath $src.FullName -Pattern '^\s*(axiom|unsafe|opaque)\s+\w+\s*:|\bsorry\b|\badmit\b'
  if($bad) { throw ('Proof placeholder or trusted declaration: ' + ($bad | Out-String)) }
  if($Clean) { & lake clean; if($LASTEXITCODE -ne 0){throw 'lake clean failed.'} }
  & lake build 2>&1 | Tee-Object -FilePath (Join-Path $logsDir 'build.log')
  if($LASTEXITCODE -ne 0){throw 'lake build failed.'}
  & lake env lean ATLstarPastAudit.lean 2>&1 | Tee-Object -FilePath (Join-Path $logsDir 'audit.log')
  if($LASTEXITCODE -ne 0){throw 'Audit failed.'}
  if(Select-String -LiteralPath (Join-Path $logsDir 'audit.log') -Pattern 'sorryAx'){throw 'Unexpected sorryAx dependency.'}
  Write-Host 'Build and audit passed: ATL* with past fixed-template axiomatization.'
} finally { Pop-Location }


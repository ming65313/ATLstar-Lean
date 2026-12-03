[CmdletBinding()]
param([string]$ArchivePath)

$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'lean-env.ps1')

if ($ArchivePath) {
  if ($toolchain -ne 'leanprover/lean4:v4.36.0') {
    throw 'The offline Windows archive checksum must be updated for this toolchain.'
  }
  $archive = (Resolve-Path -LiteralPath $ArchivePath).Path
  $expectedHash = '5af5f955df6cfe37082d71c56c7d47fe620faa9f59e14b917b43976c08dc676b'
  $actualHash = (Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash
  if ($actualHash -ne $expectedHash) { throw 'The archive does not match the pinned Windows release.' }

  $toolsDir = Join-Path $atlstarRoot 'tools'
  Expand-Archive -LiteralPath $archive -DestinationPath $toolsDir -Force
  . (Join-Path $PSScriptRoot 'lean-env.ps1')
} elseif (-not (Test-Path -LiteralPath (Join-Path $portableBin 'lake.exe'))) {
  if (-not (Get-Command elan -ErrorAction SilentlyContinue)) {
    throw 'Install Elan or provide the pinned Windows ZIP with -ArchivePath.'
  }
  & elan toolchain install $toolchain
  if ($LASTEXITCODE -ne 0) { throw 'Elan could not install the pinned toolchain.' }
}

Push-Location -LiteralPath $leanProjectDir
try {
  & lean --version
  if ($LASTEXITCODE -ne 0) { throw 'Lean could not start.' }
  & lake --version
  if ($LASTEXITCODE -ne 0) { throw 'Lake could not start.' }
} finally { Pop-Location }

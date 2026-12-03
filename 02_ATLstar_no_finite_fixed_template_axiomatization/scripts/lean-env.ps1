$ErrorActionPreference = 'Stop'
$atlstarRoot = Split-Path -Parent $PSScriptRoot
$leanProjectDir = Join-Path $atlstarRoot 'lean'
$toolchain = (Get-Content -LiteralPath (Join-Path $leanProjectDir 'lean-toolchain') -Raw).Trim()
$expectedVersion = $toolchain.Split(':')[-1].TrimStart('v')

$portableBin = Join-Path $atlstarRoot "tools\lean-$expectedVersion-windows\bin"
if (Test-Path -LiteralPath (Join-Path $portableBin 'lake.exe')) {
  $env:PATH = $portableBin + [IO.Path]::PathSeparator + $env:PATH
} elseif ($env:USERPROFILE -and -not (Get-Command elan -ErrorAction SilentlyContinue)) {
  $elanBin = Join-Path $env:USERPROFILE '.elan\bin'
  if (Test-Path -LiteralPath (Join-Path $elanBin 'elan.exe')) {
    $env:PATH = $elanBin + [IO.Path]::PathSeparator + $env:PATH
  }
}

[CmdletBinding()]
param([string]$CheckFile)

$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'lean-env.ps1')
$code = Get-Command code -CommandType Application -ErrorAction SilentlyContinue | Select-Object -First 1
if (-not $code) { throw 'Add the VS Code command-line launcher (code) to PATH.' }
$workspace = Join-Path $atlstarRoot 'ATLstarNonfinite.code-workspace'
$codeArgs = @('--new-window', $workspace)
if ($CheckFile) { $codeArgs += @('--goto', [IO.Path]::GetFullPath($CheckFile)) }
& $code.Source @codeArgs
if ($LASTEXITCODE -ne 0) { throw 'VS Code could not open the workspace.' }

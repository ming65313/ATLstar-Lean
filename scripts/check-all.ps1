[CmdletBinding()]
param([switch]$Clean)
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$projects = @(Get-ChildItem -LiteralPath $root -Directory |
  Where-Object { $_.Name -match '^0[12345]_' } | Sort-Object Name)
if ($projects.Count -ne 5) { throw 'Expected all five Lean projects at the repository root.' }
foreach ($project in $projects) {
  Write-Host "=== $($project.Name) ==="
  & (Join-Path $project.FullName 'scripts\check.ps1') -Clean:$Clean
}
Write-Host 'All five Lean projects passed.'

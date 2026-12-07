[CmdletBinding()]
param([switch]$Clean)
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$projects = @(Get-ChildItem -LiteralPath $root -Directory |
  Where-Object { $_.Name -match '^0[1234]_' } | Sort-Object Name)
if ($projects.Count -ne 4) { throw 'Expected all four Lean projects at the repository root.' }
foreach ($project in $projects) {
  Write-Host "=== $($project.Name) ==="
  & (Join-Path $project.FullName 'scripts\check.ps1') -Clean:$Clean
}
Write-Host 'All four Lean projects passed.'

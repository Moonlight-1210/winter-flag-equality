# Recheck these sources against an existing Mathlib checkout.
# No network access or writes to the dependency tree. All builds go into BuildRoot.
param(
 [string]$Packages = (Join-Path (Get-Location) '.lake\packages'),
 [string]$BuildRoot = (Join-Path $PSScriptRoot '..\..\work\verify'),
 [string]$Only = '*'
)
$ErrorActionPreference='Stop'
$tool='leanprover/lean4:v4.33.1'
$src = (Resolve-Path -LiteralPath $PSScriptRoot).Path
if (!(Test-Path -LiteralPath (Join-Path $Packages 'mathlib\.lake\build\lib\lean\Mathlib.olean'))) {
  throw 'Pass -Packages with a directory containing built mathlib and its sibling dependencies.'
}
New-Item -Path $BuildRoot -ItemType Directory -Force | Out-Null
$run = Join-Path (Resolve-Path -LiteralPath $BuildRoot).Path ([guid]::NewGuid().ToString('N'))
New-Item -Path $run -ItemType Directory | Out-Null
$env:TEMP=$run
$env:TMP=$run
$env:LEAN_PATH=$run+';'+((Get-ChildItem -LiteralPath $Packages -Directory | ForEach-Object {Join-Path $_.FullName '.lake\build\lib\lean'}) -join ';')
$files=Get-ChildItem -LiteralPath $src -Filter '*.lean' -File
$byName=@{}
foreach ($f in $files) {$byName[$f.BaseName]=$f}
$checked=@{}
function Confirm-LeanSource([string]$ModuleName){
 if ($checked.ContainsKey($ModuleName)) {return}
 $file=$byName[$ModuleName]
 if ($null -eq $file) {throw "Missing $ModuleName"}
 $source=Get-Content -LiteralPath $file.FullName -Raw -Encoding UTF8
 foreach ($m in [regex]::Matches($source,'(?m)^import\s+([A-Za-z0-9_.]+)')) {
  $dep=$m.Groups[1].Value
  if ($byName.ContainsKey($dep)) {Confirm-LeanSource $dep}
 }
 if ($source -match '(?m)^\s*(axiom|unsafe|opaque)\b|\b(sorry|admit|native_decide|ofReduceBool)\b') {throw "Review proof escape or opaque declaration in $ModuleName"}
 $dest=Join-Path $run ($ModuleName+'.olean')
 $log=Join-Path $run ($ModuleName+'.txt')
 $before=(Get-FileHash -Algorithm SHA256 -LiteralPath $file.FullName).Hash
 Write-Host "Checking $ModuleName"
 $lines = & lean "+$tool" -j2 -R $src -o $dest $file.FullName 2>&1
 $exit=$LASTEXITCODE
 $lines | Set-Content -Encoding UTF8 -LiteralPath $log
 if ($exit -ne 0 -or ($lines -join " ") -match 'sorryAx|lean\.ofReduceBool|declaration uses .sorry.') {
   $lines | Write-Host
   throw "Failed $ModuleName"
 }
 $after=(Get-FileHash -Algorithm SHA256 -LiteralPath $file.FullName).Hash
 if ($after -ne $before) {throw "Source changed during verification in $ModuleName"}
 $checked[$ModuleName]=$true
 "$before  $($file.Name)" | Add-Content -Encoding UTF8 -LiteralPath (Join-Path $run 'sha256.txt')
}
& lean "+$tool" --version
if ($LASTEXITCODE -ne 0) {throw 'Lean toolchain unavailable.'}
foreach($f in $files){if($f.BaseName -like $Only){Confirm-LeanSource $f.BaseName}}
if ($checked.Count -eq 0) {throw 'No matching module.'}
Write-Host "Verified $($checked.Count) modules. Logs in $run"


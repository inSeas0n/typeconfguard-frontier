$ErrorActionPreference = 'Stop'
$repoRoot = Split-Path -Parent $PSScriptRoot
$outDir = Join-Path $repoRoot 'artifacts\build'
New-Item -ItemType Directory -Path $outDir -Force | Out-Null

$vcvars = 'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat'
if (-not (Test-Path $vcvars)) {
    throw "VS 2022 BuildTools vcvars64.bat not found at $vcvars"
}

$src = Join-Path $PSScriptRoot 'typeconfguard_core.cpp'
$dllOut = Join-Path $outDir 'typeconfguard_core.dll'
$objOut = Join-Path $outDir 'typeconfguard_core.obj'
$libOut = Join-Path $outDir 'typeconfguard_core.lib'

$cmd = "`"$vcvars`" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /LD /W3 `"$src`" /Fo`"$objOut`" /Fe`"$dllOut`" /link /IMPLIB:`"$libOut`""
cmd /c $cmd
if ($LASTEXITCODE -ne 0) {
    exit $LASTEXITCODE
}
Write-Host "Compiled $dllOut successfully."

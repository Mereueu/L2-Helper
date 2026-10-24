# Builds "L2 Helper.exe" (one file, asks for admin rights) next to this script.
# Needs: Python 3.14 with pyinstaller, winrt (OCR) packages; license_secret.txt
# next to this script (64 hex digits - kept out of the repository).
$ErrorActionPreference = "Stop"
$here = $PSScriptRoot
if (-not (Test-Path "$here\license_secret.txt")) { throw "license_secret.txt is missing (see README)" }
$work = Join-Path $env:TEMP "l2helper_build"
py -3.14 -m PyInstaller --noconfirm --onefile --console --uac-admin --name "L2 Helper" `
    --icon "$here\l2helper.ico" --distpath $here --workpath "$work\work" --specpath $work `
    --add-data "$here\license_secret.txt;." `
    --collect-all winrt --hidden-import winrt.windows.media.ocr `
    --hidden-import winrt.windows.globalization --hidden-import winrt.windows.graphics.imaging `
    --hidden-import winrt.windows.storage.streams --exclude-module PIL "$here\random_clicker.py"
Get-Item "$here\L2 Helper.exe" | Select-Object FullName, Length, LastWriteTime

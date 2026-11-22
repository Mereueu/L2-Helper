# Builds "L2 Helper.exe" (one file, asks for admin rights) next to this script.
# Needs: Python 3.14 with pyinstaller, winrt (OCR) packages; license_secret.txt
# next to this script (64 hex digits - kept out of the repository).
# Auto Walk / Patrol also need numpy, opencv-python-headless and Pillow, and
# the in-memory position reader (tools\l2_reader.py) needs capstone and pefile;
# the geodata\ folder goes next to the .exe (not packed in - it's ~950 MB).
# -Trainer builds "L2 Trainer.exe" instead (tools\l2_train.py): needs torch and
# transformers, comes with a folder of its own (~5 GB) and no license secret.
param([switch]$Trainer)
$ErrorActionPreference = "Stop"
$here = $PSScriptRoot
$work = Join-Path $env:TEMP "l2helper_build"
if ($Trainer) {
    $files = "L2 Trainer files"
    py -3.14 -m PyInstaller --noconfirm --onedir --console --name "L2 Trainer" --icon "$here\l2helper.ico" `
        --contents-directory $files --distpath "$work\dist" --workpath "$work\work_trainer" --specpath $work `
        --paths "$here\tools" --hidden-import transformers.models.dinov2.modeling_dinov2 `
        --hidden-import transformers.models.dinov2.configuration_dinov2 --exclude-module random_clicker `
        --exclude-module l2_geonav --exclude-module tkinter "$here\tools\l2_train.py"
    if ($LASTEXITCODE) { throw "PyInstaller failed" }
    # Next to L2 Helper.exe: Capture\, geodata\ and the model are looked for beside the program.
    if (Test-Path "$here\$files") { Remove-Item "$here\$files" -Recurse -Force }
    Move-Item "$work\dist\L2 Trainer\$files" $here
    Move-Item "$work\dist\L2 Trainer\L2 Trainer.exe" $here -Force
    Get-Item "$here\L2 Trainer.exe" | Select-Object FullName, Length, LastWriteTime
    return
}
if (-not (Test-Path "$here\license_secret.txt")) { throw "license_secret.txt is missing (see README)" }
py -3.14 -m PyInstaller --noconfirm --onefile --console --uac-admin --name "L2 Helper" `
    --icon "$here\l2helper.ico" --distpath $here --workpath "$work\work" --specpath $work `
    --add-data "$here\license_secret.txt;." `
    --collect-all winrt --hidden-import winrt.windows.media.ocr `
    --hidden-import winrt.windows.globalization --hidden-import winrt.windows.graphics.imaging `
    --hidden-import winrt.windows.storage.streams `
    --paths "$here\tools" --hidden-import l2_geonav --hidden-import l2_route `
    --hidden-import l2_geodata --hidden-import l2_minimap --hidden-import l2_recorder `
    --hidden-import l2_replay --hidden-import l2_reader --hidden-import l2_brain `
    --collect-all capstone --hidden-import pefile --collect-submodules ordlookup `
    --collect-all av `
    --exclude-module torch --exclude-module torchvision `
    --exclude-module transformers "$here\random_clicker.py"
Get-Item "$here\L2 Helper.exe" | Select-Object FullName, Length, LastWriteTime

Paper II: Module 10 — CuspRescaling

Download the ZIP once, then in Windows PowerShell:
cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module10_CuspRescaling.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\CuspRescaling.lean
lake env lean PaperIIClean/CuspRescaling.lean
$LASTEXITCODE

Expected: 18 axiom reports, zero errors or warnings, exit code 0.
Once clean:
lake build PaperIIClean.CuspRescaling
$LASTEXITCODE

Only standard axioms (propext, Classical.choice, Quot.sound) or a subset are allowed in the audits. The code has not been compiled in the preparation environment. See MODULE10_ALIGNMENT.md for the scope of the formalization.

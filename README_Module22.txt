Module 22 — PrincipalUnitTopology
Prerequisite: the corrected, verified Module 21 and all its imports.
Extract into the existing project, then execute in PowerShell:

cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module22_PrincipalUnitTopology.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\PrincipalUnitTopology.lean
lake env lean PaperIIClean/PrincipalUnitTopology.lean
$LASTEXITCODE
lake build PaperIIClean.PrincipalUnitTopology
$LASTEXITCODE

Require exit code 0, no errors or warnings, and all 11 #print axioms outputs containing only standard Lean axioms. The candidate has not been compiled in the preparation environment. Read MODULE22_ALIGNMENT.md for the exact limitations.

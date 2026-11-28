Extract the archive into C:\Lean\PaperII_Faithful. In PowerShell:
cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module26_DicksonQuadraticCoefficient.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\DicksonQuadraticCoefficient.lean
lake env lean PaperIIClean/DicksonQuadraticCoefficient.lean
$LASTEXITCODE
lake build PaperIIClean.DicksonQuadraticCoefficient
$LASTEXITCODE
Both exit codes should be zero, no errors or warnings, all 20 audits standard axioms only.

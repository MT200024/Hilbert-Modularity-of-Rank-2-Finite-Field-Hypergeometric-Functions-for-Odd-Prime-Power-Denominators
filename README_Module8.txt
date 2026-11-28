Module 8: ResidualInvolution.lean
Extract this ZIP at C:\Lean\PaperII_Faithful. It contains one new Lean source file and two documentation files. It does not replace prior Lean files.

PowerShell:
cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module8_ResidualInvolution.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\ResidualInvolution.lean
lake env lean PaperIIClean/ResidualInvolution.lean
$LASTEXITCODE
lake build PaperIIClean.ResidualInvolution
$LASTEXITCODE

Expected: 11 axiom reports with only standard Lean axioms or none; no errors or warnings; exit code 0 for both commands. This is the target, not a preverified build.

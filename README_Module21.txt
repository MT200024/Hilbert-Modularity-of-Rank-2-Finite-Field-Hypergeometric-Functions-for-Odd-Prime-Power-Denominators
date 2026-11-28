Module 21 — TeichmullerCharacter
Candidate; not compiled here. Requires the successfully built Module 20 and its dependencies.

PowerShell:
cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module21_TeichmullerCharacter.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\TeichmullerCharacter.lean
lake env lean PaperIIClean/TeichmullerCharacter.lean
$LASTEXITCODE
lake build PaperIIClean.TeichmullerCharacter
$LASTEXITCODE

Require both exit codes 0, no errors, no warnings, and all 19 printed axiom audits restricted to the standard Lean axioms. A clean audit does not certify all hypotheses of the manuscript.

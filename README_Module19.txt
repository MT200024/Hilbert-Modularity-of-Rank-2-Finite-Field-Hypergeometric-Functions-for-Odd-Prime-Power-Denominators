Module 19 — ResidualFrobeniusDensity
Requires the verified Modules 1–18 in C:\Lean\PaperII_Faithful.
Extract this ZIP into the project root. No existing Lean modules are replaced.

cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module19_ResidualFrobeniusDensity.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\ResidualFrobeniusDensity.lean
lake env lean PaperIIClean/ResidualFrobeniusDensity.lean
$LASTEXITCODE
lake build PaperIIClean.ResidualFrobeniusDensity
$LASTEXITCODE

Expected: both exit codes 0, no errors or warnings, 18 audits with only standard Lean axioms. Run Lake build only after the direct compilation passes. See alignment report for explicit unformalized arithmetic inputs.

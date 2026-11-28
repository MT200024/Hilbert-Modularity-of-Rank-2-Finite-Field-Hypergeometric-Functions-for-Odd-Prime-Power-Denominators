Module 20: OrdinaryPrincipalUnits.lean
Prerequisites: completed Modules 14 and 19, Lean 4.34.0 / project mathlib.
Extract at C:\Lean\PaperII_Faithful. No existing Lean files are replaced.

cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module20_OrdinaryPrincipalUnits.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
code .\PaperIIClean\OrdinaryPrincipalUnits.lean
lake env lean PaperIIClean/OrdinaryPrincipalUnits.lean
$LASTEXITCODE
lake build PaperIIClean.OrdinaryPrincipalUnits
$LASTEXITCODE

Only advance after zero errors/warnings and all 19 axiom audits list only standard Lean axioms (or none). Expected exit codes: 0. Candidate not compiled in this runtime. See alignment report for scope and gaps.

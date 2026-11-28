PAPER II — MODULE 4: CYCLOTOMIC FIELDS AND DESCENT (ADDITIONAL RESULTS)

Prerequisite: locally verified Step 11 version 2, PaperIIClean/CyclotomicFixedField.lean.
This ZIP adds a new file only and does not replace verified source files.

PowerShell (run each command separately):
cd C:\Lean\PaperII_Faithful
Expand-Archive -Path "$HOME\Downloads\PaperII_Module4_CyclotomicDescent.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
lake build PaperIIClean.CyclotomicFixedField
$LASTEXITCODE
lake env lean PaperIIClean/CyclotomicDescent.lean
$LASTEXITCODE
lake build PaperIIClean.CyclotomicDescent
$LASTEXITCODE

Each exit code must be zero. Check all eight axiom reports for absence of sorryAx
and custom axioms, and check for compilation errors and warnings. Stop at any
failed command and retain the full output. Do not reinstall Mathlib.

Scope: order-two inversion for N > 2, stabilizer of the symmetric sum, and
independence of the primitive numerator. These are field-theoretic results;
the descent of hypergeometric Galois representations and comparison with
parameter multisets are not asserted here. No complete manuscript statement
is counted as verified without exact alignment to its source.

Status: source prepared against Step 11 v2 and Mathlib documentation. Lean is
not installed in the preparation environment, so local compilation is required.

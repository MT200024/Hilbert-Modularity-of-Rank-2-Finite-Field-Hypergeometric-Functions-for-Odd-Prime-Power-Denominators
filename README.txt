Paper II Faithful — Step 9 candidate patch (Lean 4.34.0 target)

Copy PaperIIClean/GPRVNonPower.lean into the existing project directory of the same name. No existing files are replaced. Do not delete .lake or reinstall Mathlib.

PowerShell:
cd C:\Lean\PaperII_Faithful
lake env lean PaperIIClean/GPRVNonPower.lean
$LASTEXITCODE

The first command selects the project; the second checks the new source and prints five axiom audits; the third displays its exit code (0 means success). Inspect warnings and errors as well. The source is a candidate, not kernel-tested here; Mathlib API compatibility in 4.34.0 is not confirmed. Send the complete output for corrections if necessary. The five intended declarations are listed at the bottom of the Lean file. Only standard Lean axioms are acceptable. This patch does not yet connect the result to the Step 8 Kummer theorem or modify the root library imports. No manuscript statement is newly certified until local verification.

Mathematics: Mathlib uses exp(-1) for order of vanishing +1. Taking log of a p-th power produces an integer multiple of p; the integer obstruction rules out -1. The two factors 1-xi*x and 1-x have valuation 1 in the multiplicative convention.

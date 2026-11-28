Paper II — Module 14: LocalOrdinaryAlgebra

Prerequisite: Modules 12 and 13 have been successfully built in your
existing PaperII_Faithful project, with the corrected local sources.
This archive adds one new Lean file and documentation, and does not
replace any earlier Lean file or toolchain configuration.

1. cd C:\Lean\PaperII_Faithful
2. Expand-Archive -Path "$HOME\Downloads\PaperII_Module14_LocalOrdinaryAlgebra.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
3. code .\PaperIIClean\LocalOrdinaryAlgebra.lean
4. lake env lean PaperIIClean/LocalOrdinaryAlgebra.lean
5. $LASTEXITCODE
6. If 0, with no warnings and all 35 new axiom audits clean:
   lake build PaperIIClean.LocalOrdinaryAlgebra
7. $LASTEXITCODE

Expected exit code: 0 for both compilation and build. Accepted axiom
reports: any subset of propext, Classical.choice, Quot.sound, or no
axioms. Do not ignore errors or warnings. Reports from imported modules
may also appear during Lake builds. The source is uncompiled by the
assistant and requires your local Lean 4.34.0 verification.

See MODULE14_ALIGNMENT.md and MANUSCRIPT_INDEX_MODULE14.tsv for the
precise scope and outstanding proof dependencies.

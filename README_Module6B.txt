Module 6B — Labelled graph and transfer identities

1. From PowerShell in C:\Lean\PaperII_Faithful:
   Expand-Archive -Path "$HOME\Downloads\PaperII_Module6B_LabelledGraphTransfer.zip" -DestinationPath "C:\Lean\PaperII_Faithful" -Force
2. Compile:
   lake env lean PaperIIClean/LabelledGraphTransfer.lean
   $LASTEXITCODE
3. If the exit code is 0, build:
   lake build PaperIIClean.LabelledGraphTransfer
   $LASTEXITCODE
4. Send the full output, including all warnings and errors, and the 16 axiom reports.

Expected: exit code 0, zero errors and warnings, standard Lean axioms only (or fewer). The package is statically inspected but not locally compiled by its author. It imports Mathlib, so a first build may need more cached modules than earlier stages.
No previous files are overwritten by these new files. See MODULE6B_ALIGNMENT.md for exact scope and remaining geometric dependencies.

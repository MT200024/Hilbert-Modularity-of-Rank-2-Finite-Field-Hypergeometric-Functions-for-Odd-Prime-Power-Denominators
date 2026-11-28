PAPER II — MODULE 6A: Dickson polynomial and deck algebra

Source: latest author-supplied Pasted text.txt, uploaded 2026-11-24.
SHA256 of source: 6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b
This additive ZIP does not replace any previous Lean source or project configuration.
Prerequisite: successful local build of PaperIIClean.EulerQuotientGeometry.

PowerShell (project root):
  cd C:\Lean\PaperII_Faithful
  Expand-Archive -Path "$HOME\Downloads\PaperII_Module6A_DicksonDeckAlgebra.zip" -DestinationPath . -Force
  lake build PaperIIClean.EulerQuotientGeometry
  lake env lean PaperIIClean/DicksonDeckAlgebra.lean
  $LASTEXITCODE
  lake build PaperIIClean.DicksonDeckAlgebra
  $LASTEXITCODE

Only proceed to the final build if the compilation succeeds. Inspect all 17 axiom reports.
Expected: no errors, no warnings, no sorryAx and no custom axioms.
Lean is not installed in the preparation environment. These are candidate proofs, not a verified build.
The module is not automatically added to the project's umbrella import.

Scope: proves polynomial recurrence and scalar identities over fields, including the exact Dickson quotient equation; proves the scalar deck conjugation identity and the ring commutation consequence. It does not establish the complete geometric quotient, genus, separability, cohomological decomposition, or Jacobian correspondence.
See MODULE6A_ALIGNMENT.md for the exact manuscript labels and outstanding work.

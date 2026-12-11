# Paper II — faithful Lean 4 research formalization, clean restart

**Target:** *Hilbert Modularity of Finite-Field Hypergeometric Functions for Odd Prime-Power Denominators*.

## Official Paper II verification environment (2026-12-11)

The author has explicitly selected **Lean v4.36.0** as the final verification toolchain for the entire Paper II article. This supersedes earlier requirements to return to Lean v4.34.0, including historical correspondence entries. Backward compatibility with v4.34.0 is no longer a certification criterion. The current integration branch already pins v4.36.0 and its compatible dependency revisions. Preserve the exact LaTeX source and all existing verified evidence. The main branch's older environment is retained as a historical baseline until the compatible integration is independently replayed; do not change its version string alone without migrating the dependency pins and proofs together.

For final article certification, independently replay all exact manuscript declarations and transitive dependencies under the pinned v4.36.0 environment. Require successful compilation, exact source correspondence, zero admitted proofs / sorryAx, and no axioms beyond propext, Classical.choice and Quot.sound. Previously certified results on other toolchains require replay under v4.36.0 before claiming a unified whole-article certificate. Keep the current Proposition 15 sequential heavy campaign, checkpoint recovery and lightweight independent development. Do not invalidate saved checkpoints or rebuild just to change a version policy. This policy change alone certifies no additional manuscript statement.

## Important scope statement

This project **does not yet provide machine-checked proofs of all 56 manuscript statements**. It provides a complete, label-preserving, verbatim statement + proof dossier and a newly organized Mathlib-based executable **foundation**. No declaration has been inserted to assume the conclusion of the main theorem.

A project that compiles is *not* a proof of the research paper unless the exact research statements have been formalized and proved. Review `STATUS.md` and `inventory/CROSSWALK_56.md` before making claims of formal verification.

## What is included

- `manuscript/PaperII_source_2026-11-23.tex`: **exact user-attached manuscript**, SHA-256 `6a084814b89e29a1bce9ff1ebf9afa766050a0d210796c86d1b6b3adcbb7d72b`.
- `inventory/statement_index.csv`: one entry for each of all **56** labeled statements.
- `inventory/verbatim_statements/`: 56 standalone source-statement files with associated proof excerpts (when found) and internal references.
- `inventory/CROSSWALK_56.md`: origin, dependencies and actual verification status for every statement.
- `paper_statements/`: one Lean-source documentary module per paper section, carrying verbatim LaTeX statements as comments. **These are not Lean theorem declarations**.
- `PaperIIClean/`: 7 source modules defining and proving *elementary supporting mathematics*, not the manuscript's main theorems.
- `experimental/CyclotomicCM.lean`: a proposed actual cyclotomic field degree-two proof; **not part of the default import tree and not compiled**.
- `AxiomReport.lean`: kernel dependency report for the elementary lemmas only.
- `scripts/static_audit.py`: exact-source inventory/forbidden-placeholder audit.
- `scripts/verify.ps1`: reproducible Windows PowerShell commands.
- `STATUS.md`: the complete honesty report.

## Windows 11 + Visual Studio Code (PowerShell)

Do not delete your existing `C:\Lean\P2Fresh` until you have an independent backup. Use a new folder, e.g. `C:\Lean\PaperII_Faithful`.

```powershell
New-Item -ItemType Directory C:\Lean\PaperII_Faithful -Force
Expand-Archive "$HOME\Downloads\PaperII_Faithful_Lean_Research_2026-11-23.zip" -DestinationPath C:\Lean\PaperII_Faithful -Force
cd C:\Lean\PaperII_Faithful
code .
```

From the VS Code terminal:

```powershell
lean --version
lake --version
python .\scripts\static_audit.py
lake build PaperIIClean
lake env lean AxiomReport.lean
```

If the Mathlib package is not yet installed, run `lake update` and `lake exe cache get` before rebuilding. Use `lake update` only to recover missing dependencies; it may change `lake-manifest.json` if the pin is inconsistent. For exact reproducibility retain the included toolchain/manifest and do not independently upgrade Mathlib.

### Optional experimental module

```powershell
lake env lean .\experimental\CyclotomicCM.lean
```

An experimental-module error must not be hidden or used as a basis for claiming the manuscript's cyclotomic lemma has been proved.

## How we will proceed toward all 56 results

1. Build and verify the independent foundational modules.
2. Formalize and prove the exact three definitions and structural number-field facts.
3. Formalize all remaining statements with exact typed objects and compare quantifiers and normalizations with the LaTeX.
4. For each published theorem not yet formalized in Mathlib, mark the *specific missing input* rather than introduce a new axiom.
5. Work through the manuscript dependency DAG, then audit the final global theorem; do not promote any label before independent verification.

**Build status**: not run in this environment because Lean/Lake are unavailable. This is an explicit limitation, not a build success.

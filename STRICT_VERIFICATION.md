# Strict verification

The default Lean library imports every tracked .lean file under PaperIIClean/.
The workflow validates this inventory before compiling. To add a mathematical
module, add its import to PaperIIClean.lean.

Run locally:

    lake build
    python scripts/verification_report.py

The script tests the auditor against a valid theorem, a custom axiom, an
incomplete proof, and a proof indirectly relying on the incomplete proof.
It then audits the imported Lean environment by defining module and rejects
any dependency outside propext, Classical.choice and Quot.sound, or any
unsafe declaration found in scope. The report includes kernel-generated
declarations and their kinds. Reports are uploaded as CI artifacts, not
committed as mathematical certification. A missing or inconsistent report
fails the audit. Root-level historical AxiomReport files are diagnostics,
not part of the mathematical library inventory.

This verifies imported kernel declarations, not informal manuscript
correspondence, imported hypotheses, or the completeness of the main
modularity proof. The initial implementation requires cloud validation.

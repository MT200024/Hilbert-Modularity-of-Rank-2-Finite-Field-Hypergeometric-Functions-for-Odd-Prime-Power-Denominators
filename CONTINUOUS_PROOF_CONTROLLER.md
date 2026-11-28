# Continuous proof controller — first infrastructure stage

This branch is separate from the mathematical draft PR #2. Main is not modified.

## Implemented
A Python 3 standard-library controller polls the exact current draft head and its
verification workflow every 30 seconds by default, retrieves failed build logs,
writes per-run JSON diagnostics, deduplicates completed run attempts, and checks
whether the strict audit step actually passed. It never runs generated Lean code,
writes to GitHub, or merges. The optional OpenAI Responses API adapter proposes
bounded exact text replacements; it is explicitly opt-in because private source
and diagnostics are sent to that provider. No manuscript is uploaded by this
script. The proposed edits are unverified and must NOT be automatically applied
from the JSON. The lexical guard cannot certify statement identity.

## Running (PowerShell)
Clone or check out this infrastructure branch in a separate directory.
Use a fine-grained read-only token limited to this repository (Contents,
Actions, Pull requests: read). Set GITHUB_TOKEN through a secure environment or
credential manager. Never commit it or paste it into ChatGPT.

    python -m unittest discover -s scripts -p test_continuous_proof_controller.py
    python scripts/continuous_proof_controller.py --watch

Optional proof proposals require a separately configured API key and supported
model (LEAN_REPAIR_MODEL), and explicit permission to send private code:

    python scripts/continuous_proof_controller.py --watch --propose

Reports go to controller-reports (keep this private). The worker must run on a
persistent trusted host. A stopped process does not monitor anything. GitHub
Actions may still run separately. Run one worker per output directory.
Network/API errors stop the worker rather than repeatedly spending resources.
The proposal budget is a conservative cap based on previously reported attempts.

## Next deployment gates
1. Execute tests and a live read-only smoke test with user-authorized credentials.
2. Lock exact Lean statement types, definitions, imports and manuscript mappings.
   Use trusted Lean semantic checks before any automatic application.
3. Add isolated candidate verification with no API credentials or privileged
   write tokens visible to generated Lean; verify complete build and strict audit.
4. Use a scoped writer and non-force compare-and-swap on the draft branch only,
   after successful statement and axiom checks. Never merge automatically.
5. Add AXLE adapter only after confirming matching Lean/Mathlib version and
   project-specific import support; AXLE check alone is not strict verification.
6. Deploy on an always-on host with bounded retries, spend limits, logs, and a
   stop switch. Then disable overlapping hourly repairs to prevent races.

References:
- https://axle.axiommath.ai/v1/docs/
- https://api.axle.axiommath.ai/v1/docs/tools/verify_proof/
- https://docs.github.com/en/rest/actions/workflow-jobs
- https://docs.github.com/en/actions/concepts/security/github_token

GitHub's ordinary workflow GITHUB_TOKEN pushes do not generally trigger new
workflow runs. A future writer needs a separate authorized trigger mechanism.
This stage is deliberately read-only, not a deployed autonomous repair agent.

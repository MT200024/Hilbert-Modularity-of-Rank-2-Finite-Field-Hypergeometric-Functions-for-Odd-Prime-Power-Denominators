# Stage 2: Read-only manuscript inventory

The author is the sole authority for manuscript revisions. The system may
suggest mathematical corrections in a report but must never edit LaTeX.
No automatic change to a theorem, hypothesis, definition, or main branch.
No private manuscript transfer to an external API by this stage.

The reader recognizes literal theorem, lemma, proposition, definition and
corollary environments in a single UTF-8 source. Claim, remark and notation
counts are separate. Comments and nested equation labels are excluded.
Unsupported literal includes, verbatim environments and unbalanced environments
stop the audit. This is not a full TeX parser; macros and conditional TeX
may defeat extraction and require manual review.

The existing MODULE32 alignment table is historical, not a current certification.
A match of labels, kinds and line numbers never certifies statement equivalence.
The report includes exact source spans, prior mapping rows, differences, and
SHA-256 fingerprints. All semantic and mathematical certification flags remain
false. Source and mapping are read as bytes and rechecked before and after
report output. Output is a new exclusive JSON file, never an overwrite.
This is a read-only application policy with drift detection, not an OS sandbox.

PowerShell, from the controller directory:

    python -m unittest discover -s scripts -p test_manuscript_audit.py
    python scripts/statement_alignment.py --manuscript "C:\path\to\author-approved.tex" --mapping .\MANUSCRIPT_CUMULATIVE_ALIGNMENT_MODULE32.tsv

Use the exact author-approved source (including original line breaks). The
inventory baseline has 56 labels; a discrepancy is a review item, not proof of
a mathematical error. Exit 0: no inventory differences, 2: review items,
1: input or processing error. Reports contain private manuscript text; do not
commit them or upload them. For later audits of the same approved version,
pass --expected-sha256 with its previously reviewed fingerprint. A deliberate
new manuscript version requires author approval and a fresh baseline.

Next gates: semantic Lean declaration/type and definition locking; current
kernel audit evidence, isolated candidate verification; mathematical referee
suggestions. No auto-application and no API activation yet.

"""Compare the two proof replays. No component can issue a certificate."""
import hashlib
import json
import os
from pathlib import Path

evidence = Path('evidence')
sha = os.environ['GITHUB_SHA']
jobs = json.loads(os.environ['JOB_RESULTS'])
checks = {}
failures = []

def audit(folder, stem, count):
    root = evidence / folder
    log = root / (stem + '-audit.txt')
    key = folder + '/' + stem
    if not log.is_file() or not (root / 'revision.txt').is_file() or (root / 'revision.txt').read_text().strip() != sha:
        failures.append(key + ' missing or stale')
        return None
    rows = log.read_text().splitlines()
    if len(rows) != count or not all(r.startswith('PASS ') for r in rows):
        failures.append(key + ' audit incomplete')
        return None
    checks[key] = dict(rows=count, sha256=hashlib.sha256(log.read_bytes()).hexdigest())
    return rows

for worker, mod, size in [('charts','Prop15QuotientCharts',5),
                          ('transfer','Prop15CyclicTransfer',20),
                          ('fixedtrace','Prop15FixedTrace',3),
                          ('fixedtrace','Priority14Index',6),
                          ('fixedtrace','Priority14',16),
                          ('fixedtrace','Prop15InvariantField',6),
                          ('fixedtrace','Priority15',12),
                          ('characters','Priority16',10),
                          ('characters','Priority17',17),
                          ('characters','Priority17Primitive',7),
                          ('transfer','Prop15CyclicCharts',19),
                          ('transfer','Prop15CyclicPresentation',30),
                          ('transfer','Prop15ChartRank',1),
                          ('characters','Prop15PrimitiveDescent',1),
                          ('characters','Prop15CharacterProjector',5),
                          ('characters','DicksonPrimitiveLabels',4),
                          ('characters','DicksonQuotientDescent',3)]:
    a = audit('prop15-' + worker, mod, size)
    b = audit('prop15-replay', mod, size)
    if a != b:
        failures.append('Replay disagreement in ' + mod)
audit('prop15-legacy', 'Prop15Algebra', 6)
audit('prop15-legacy', 'Prop15CharacterProjector', 5)
audit('prop15-legacy', 'DicksonPrimitiveLabels', 4)
audit('prop15-legacy', 'DicksonQuotientDescent', 3)
audit('prop15-legacy', 'Prop15PrimitiveDescent', 1)
geo = 'actual-jacobian-specialization-final-evidence'
independent = 'primitive-projector-independent-final-evidence'
for m,c in [('DicksonOddGenusDimension',5),('ActualDicksonLaurentComparison',6),
            ('actual_genus_cech',2), ('DicksonEulerCoordinates',5),
            ('DicksonAffineFaithful',5), ('Prop15OddModel',2), ('Prop15AllOdd',2),
            ('Prop15Fractions',1), ('Prop15AffineFractions',8),
            ('Prop15CyclicCharts',19), ('Prop15CyclicPresentation',30),
            ('ActualEulerProjectiveModel',33), ('Prop15InvariantField',6),
            ('Prop15GlobalQuotient',13), ('Priority17',17), ('ActualEulerJacobianTransfer',15),
            ('Prop15JacobianInvariant',19), ('Prop17JacobianRotation',3), ('Prop15GluedQuotient',6),
            ('Prop15LineBundle',2), ('Prop15RelativeSection',4), ('Prop15GlobalTransfer',4)]:
    if audit(geo,m,c) != audit(independent,m,c):
        failures.append('Geometry replay disagreement in ' + m)
for m,c in [('Prop15OddPowerIsogeny',1), ('Prop15NormKernel',5),
            ('Prop15KernelUnique',1), ('Prop15LevelComparison',1),
            ('Prop15JointModel',1), ('Prop15PrimitiveDimension',6),
            ('actual_primitive_isogeny',3), ('actual_jacobian_maps',6)]:
    if audit(geo,m,c) != audit(independent,m,c):
        failures.append('Primitive factor replay disagreement in ' + m)
for name, job in jobs.items():
    if job['result'] != 'success':
        failures.append(name + ' ' + job['result'])
remaining = [
    'Review the invariant field, the affine chart and the smooth projective model as one quotient claim.',
    'Realize Euler cyclic transfer, quadratic transfer, the commuting squares and the spanning characters for the actual maps.',
    'Match the projector image to Definition 16 over K_N and check the full odd-N scope.',
    'Replay the complete geometric argument on the manuscript toolchain and check the final theorem.'
]
out = dict(revision=sha, label='prop:Dickson-quotient', status='OPEN',
           evidence=checks, failures=failures, remaining=remaining)
Path('prop15-review.json').write_text(json.dumps(out, indent=2) + '\n')
lines = ['## Proposition 15 remains open', '',
         f'{len(checks)} component audit files checked at {sha}.',
         '', '### Verification failures', ''] + ['- ' + r for r in failures or ['None']] + [
         '', '### Outstanding correspondence', ''] + ['- ' + r for r in remaining]
with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as f:
    print('\n'.join(lines), file=f)
if failures:
    raise SystemExit('\n'.join(failures))

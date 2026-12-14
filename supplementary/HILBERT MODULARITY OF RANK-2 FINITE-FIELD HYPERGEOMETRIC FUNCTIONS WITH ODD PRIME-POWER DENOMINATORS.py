#!/usr/bin/env python3
"""Reproducible exact checks for the N=25 boundary appendix of Paper II.

Requires SymPy. Verifies the coefficient and distance valuations,
Newton polygons, Sylvester discriminant, and ramified reductions
used in Appendix C.
"""
from collections import Counter, defaultdict
from fractions import Fraction

import sympy as sp

x, h, t, u = sp.symbols('x h t u')

def dickson(n):
    d0, d1 = sp.Integer(2), x
    if n == 0: return sp.Poly(d0, x)
    for j in range(2, n + 1):
        d0, d1 = d1, sp.expand(x*d1-d0)
    return sp.Poly(d1, x)

def vp(z, p=5):
    z = int(z)
    if z == 0: return None
    z = abs(z)
    n = 0
    while z % p == 0:
        z //= p
        n += 1
    return n

def lower_hull(points):
    hull=[]
    for point in points:
        while len(hull)>=2:
            (x1,y1),(x2,y2)=hull[-2:]
            (x3,y3)=point
            cross=(x2-x1)*(y3-y1)-(y2-y1)*(x3-x1)
            if cross<=0: hull.pop()
            else: break
        hull.append(point)
    return hull

D25=dickson(25).as_expr()
polys={}
positive_power_valuations = [
    4, 4, 3, 3, 2, 4, 4, 3, 3, 2, 4, 4, 2,
    2, 1, 3, 3, 2, 2, 1, 3, 3, 2, 2, 0,
]
for k in (4,5):
    poly=sp.Poly(sp.expand(D25.subs(x,h-2)+2-4*5**k),h)
    polys[k]=poly
    points=[(i,vp(poly.nth(i))) for i in range(26)]
    valuations = [valuation for _, valuation in points]
    assert valuations == [k] + positive_power_valuations, (k, valuations)
    hull=lower_hull(points)
    print(f'k={k}, valuations={valuations}')
    print('  Newton vertices:',hull)
    expected=([(0,4),(5,2),(25,0)] if k==4 else
              [(0,5),(1,4),(5,2),(25,0)])
    assert hull==expected, (k,hull)

# The outer polynomial at depth four, expressed in h = Y + 2.
outer = sp.Poly(dickson(5).as_expr().subs(x, h - 2) + 2 - 4 * 5**4, h)
outer_points = [
    (i, vp(outer.nth(i))) for i in range(outer.degree() + 1)
    if outer.nth(i) != 0
]
outer_hull = lower_hull(outer_points)
assert outer_hull == [(0, 4), (1, 2), (5, 0)], outer_hull
print('Outer polynomial at depth four, Newton vertices:', outer_hull)

# First ramified rescaling at k=4: pi^20=5 and h=pi^2 X.
# The normalized residual polynomial is computed from those terms with
# the minimum pi-adic order among c_i*(pi^2 X)^i.
P=polys[4]
weights={i:20*vp(P.nth(i))+2*i for i in range(26)}
minweight=min(weights.values())
X=sp.symbols('X')
residue=sp.Poly(sum((int(P.nth(i))//5**vp(P.nth(i))%5)*X**i
                    for i in range(26) if weights[i]==minweight),X,modulus=5)
expected_residue=sp.Poly(X**5*(X**10+1)**2,X,modulus=5)
print('k=4 normalized first-rescaling residue:',residue.as_expr())
assert residue==expected_residue

# Difference polynomial for five-point Dickson fibres.
Z=sp.symbols('Z')
F=sp.Poly(dickson(5).as_expr().subs(x,Z-2)+2,Z).as_expr()
G=sp.Poly(sp.div(sp.Poly(sp.expand(F.subs(Z,u+t)-F.subs(Z,u)),t),
                  sp.Poly(t,t))[0].as_expr(),t)
assert G.degree()==4

def coefficient_valuation(polynomial, depth):
    terms = sp.Poly(polynomial, u).terms()
    valuations = [
        vp(coefficient) + exponent[0] * depth
        for exponent, coefficient in terms
    ]
    minimum = min(valuations)
    # A unique minimum ensures that evaluating at u of this depth
    # cannot raise the valuation by cancellation.
    assert valuations.count(minimum) == 1, (polynomial, depth)
    return minimum

for vu, target in [
    (Fraction(2,5),[Fraction(9,5),Fraction(7,5),1,1,0]),
    (Fraction(1,10),[Fraction(6,5),Fraction(11,10),1,1,0]),
]:
    got = [coefficient_valuation(G.nth(i), vu) for i in range(5)]
    print(f'v5(u)={vu}; coefficient valuations:', got)
    assert got==[Fraction(v) for v in target]

def sylvester_resultant(f, g):
    """Compute the resultant by the determinant of the Sylvester matrix."""
    n, m = f.degree(), g.degree()
    f_coefficients = f.all_coeffs()
    g_coefficients = g.all_coeffs()
    rows = [
        [0] * shift + f_coefficients + [0] * (m - 1 - shift)
        for shift in range(m)
    ]
    rows.extend(
        [0] * shift + g_coefficients + [0] * (n - 1 - shift)
        for shift in range(n)
    )
    return sp.Matrix(rows).det(method='domain-ge')


# Compute the discriminant of the monic depth-five polynomial directly
# from its coefficients, then compare with the closed Dickson formula.
s = 4 * 5**5 - 2
Q = sp.Poly(D25 - s, x)
n = Q.degree()
assert Q.is_monic
discriminant = (-1) ** (n * (n - 1) // 2) * sylvester_resultant(Q, Q.diff())
closed = 25**25 * (s * s - 4)**12
assert discriminant == closed == 2**72 * 5**110 * 11**12 * 71**12
assert vp(discriminant) == 110
print('Sylvester discriminant factors:', sp.factorint(discriminant))


def root_of_unity_depth(j):
    """Return v_5(1 - zeta_25**j) for j nonzero modulo 25."""
    assert j % 25
    return Fraction(1, 4) if j % 5 == 0 else Fraction(1, 20)


centre_distances = Counter(
    root_of_unity_depth(j - k) + root_of_unity_depth(j + k)
    for j in range(1, 13) for k in range(j + 1, 13)
)
assert centre_distances == {
    Fraction(1, 10): 45, Fraction(3, 10): 20, Fraction(1, 2): 1,
}
centre_depths = [2 * root_of_unity_depth(j) for j in range(1, 13)]
within_twins = sum((1 + depth) / 2 for depth in centre_depths)
between_twins = 4 * sum(
    depth * count for depth, count in centre_distances.items()
)
from_simple_root = 2 * sum(centre_depths)
assert (within_twins, between_twins, from_simple_root) == (7, 44, 4)
assert 2 * (within_twins + between_twins + from_simple_root) == vp(discriminant)
print('Centre distances (valuation, multiplicity):', sorted(centre_distances.items()))

# Exact ramified rescalings used in the depth-four cluster subdivision.
# Represent elements of Z[pi]/(pi^20-5) as integral coefficient sums:
# group powers pi^e by e modulo 20 and replace pi^20 with 5.
def ramified_residue(parts):
    """parts: (integer coefficient, pi exponent, variable exponent) for h.

    Return the minimal pi valuation and normalized residual polynomial.
    This computes exact integral expansions, without numerical roots.
    """
    hterms={(e,j):c for c,e,j in parts}
    powers=[{(0,0):1}]
    for _ in range(25):
        nxt=defaultdict(int)
        for (e1,j1),c1 in powers[-1].items():
            for (e2,j2),c2 in hterms.items():
                nxt[(e1+e2,j1+j2)]+=c1*c2
        powers.append(dict(nxt))
    coeffs=defaultdict(int)
    for i in range(26):
        ai=int(P.nth(i))
        if ai:
            for (e,j),b in powers[i].items():
                coeffs[(e%20,j)]+=ai*b*5**(e//20)
    order=min(r+20*vp(c) for (r,j),c in coeffs.items() if c)
    W=sp.symbols('W')
    out=sp.Poly(sum((c//5**vp(c)%5)*W**j for (r,j),c in coeffs.items()
                    if c and r+20*vp(c)==order),W,modulus=5)
    return order,out

W=sp.symbols('W')
expected=[
    ('h=pi^2 X',[(1,2,1)],50,W**5*(W**10+1)**2),
    ('X=2+pi^2 Z',[(2,2,0),(1,4,1)],70,2*(W+2)**10),
    ('X=3+pi^2 Z',[(3,2,0),(1,4,1)],70,-2*(W+2)**10),
    ('X=2,Z=3+pi W',[(2,2,0),(3,4,0),(1,5,1)],80,1+2*W**10),
    ('X=3,Z=3+pi W',[(3,2,0),(3,4,0),(1,5,1)],80,1+3*W**10),
]
for desc,parts,expected_order,expected_poly in expected:
    order,poly=ramified_residue(parts)
    assert order==expected_order, (desc,order,expected_order)
    assert poly==sp.Poly(expected_poly,W,modulus=5), (desc,poly)
    print(desc, 'normalized pi-order',order,'residue',poly.as_expr())
print('All ramified rescalings confirmed in characteristic five.')

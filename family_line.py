"""family_line: exact verification of the family
   F(a): rectangle 0 = [-c, a-c] x [-1/sqrt5, 1-1/sqrt5],  c = (2/5) sin 72 deg,  rectangles k = rotations by 72k,
for every a >= 1.

Establishes: Proposition 5.2 (F(a) is a Venn diagram iff a > a0; 42 faces with all 32 labels for 1 <= a < a0,
37 faces at a0, 32 faces above a0), the count of 960 concurrency triples, the ten of them that vanish
identically on the line L_F (Proposition 5.1(a),(b)), the 16 zeros in [1, oo) from a0 to 3.0776..., and the
ten triple points of F(a) (Theorem B), shown in the multiplicity profile {1: vertices of rectangles on no other curve, 2: points on two curves, 3: points on three curves}.

Every wall (concurrency determinant of three edge lines) restricted to the family is affine in a; its zeros
cut [1, oo) into cells on which the combinatorial type is constant (Corollary 3.7).  The script computes all
zeros exactly, then runs the exact Venn checker of exact_rectangles.py at every zero and at one point inside
every cell (the last cell is unbounded; it is tested at last zero + 1 and at a = 10^6).
Run: python family_line.py     (about 4 s)
"""
import itertools, importlib.util, functools, time
from fractions import Fraction as Fr
here = __file__.replace("family_line.py", "")
spec = importlib.util.spec_from_file_location("ex", here + "exact_rectangles.py"); E = importlib.util.module_from_spec(spec); spec.loader.exec_module(E)

t0 = time.time()
c = E.scal(Fr(2, 5), E.S)
INV_SQRT5 = E.scal(Fr(1, 5), E.SQRT5)
yb = E.neg(INV_SQRT5)
yt = E.sub(E.ONE, INV_SQRT5)
Ystar = E.sub(E.K(Fr(1, 2)), INV_SQRT5)
assert E.is_zero(E.sub(E.mul(c, c), E.scal(Fr(1, 50), E.add(E.K(5), E.SQRT5))))   # c^2 = (5+sqrt5)/50


def config(a):
    return E.rectangles(E.neg(c), E.sub(a, c), yb, yt)


# walls: exact concurrency determinants, coefficients of (X, Y, a, 1)
HC = {0: (1, 0, Fr(1, 2), 0), 1: (0, 1, 0, Fr(1, 2)), 2: (1, 0, Fr(-1, 2), 0), 3: (0, 1, 0, Fr(-1, 2))}


def normal(idx):
    k, e = divmod(idx, 4)
    return E.rot(k, (E.ONE, E.ZERO) if e % 2 == 0 else (E.ZERO, E.ONE))


def det_coeffs(t):
    i, j, k = t
    ni, nj, nk = normal(i), normal(j), normal(k)
    out = [E.ZERO] * 4
    for l, w in ((i, E.cross(nj, nk)), (j, E.cross(nk, ni)), (k, E.cross(ni, nj))):
        for q in range(4):
            if HC[l % 4][q]:
                out[q] = E.add(out[q], E.scal(HC[l % 4][q], w))
    return out


walls = []
for t in itertools.combinations(range(20), 3):
    rs = [x // 4 for x in t]
    if len(set(rs)) == 1:
        continue
    if len(set(rs)) == 2:
        same = [x for x in t if rs.count(x // 4) == 2]
        if (same[0] - same[1]) % 2 == 0:
            continue     # opposite edges: never concurrent
    walls.append(t)
# restriction to the family X = a/2 - c, Y = Ystar:  D = alpha a + beta
zeros = []
identically = []
for t in walls:
    cX, cY, ca, c1 = det_coeffs(t)
    alpha = E.add(E.scal(Fr(1, 2), cX), ca)
    beta = E.add(E.add(E.neg(E.mul(cX, c)), E.mul(cY, Ystar)), c1)
    if E.is_zero(alpha):
        if E.is_zero(beta):
            identically.append(t)
        continue
    zeros.append((E.neg(E.div(beta, alpha)), t))
print("walls", len(walls), "vanishing identically on the family", len(identically))
print("constant triples:", sum(1 for t in walls if all(E.is_zero(q) for q in det_coeffs(t)[:3])))
print("  identically vanishing triples:", identically)
cmpK = lambda x, y: E.sign(E.sub(x[0], y[0]))
zeros.sort(key=functools.cmp_to_key(cmpK))
bps = []
for z, t in zeros:
    if E.sign(E.sub(z, E.ONE)) < 0:
        continue
    if bps and E.is_zero(E.sub(bps[-1][0], z)):
        bps[-1][1].append(t)
    else:
        bps.append([z, [t]])
print("distinct zeros in [1, oo):", len(bps))
tests = [("a=1", E.ONE)]
prev = E.ONE
for z, ts in bps:
    if not E.is_zero(E.sub(z, prev)):
        tests.append(("cell", E.scal(Fr(1, 2), E.add(prev, z))))
    tests.append(("zero", z))
    prev = z
tests.append(("cell", E.add(prev, E.ONE)))
tests.append(("cell", E.K(10 ** 6)))
first_venn = None
for kind, a in tests:
    ok, nf, nd, prof = E.venn_check(config(a))
    print("%-5s a=%.12f venn=%s faces=%d masks=%d profile=%s" % (kind, E.to_float(a), ok, nf, nd, prof))
    if ok and first_venn is None:
        first_venn = (kind, a)
# a0: the zero just before the first Venn cell
print("first Venn test point:", first_venn[0], E.to_float(first_venn[1]))
for z, ts in bps:
    if E.sign(E.sub(z, first_venn[1])) < 0:
        a0, a0t = z, ts
print("a0 = %.15f exact coefficients (1,s,s^2,s^3):" % E.to_float(a0), a0, "walls:", a0t)
print("time %.1f s" % (time.time() - t0))

"""exact_rectangles: exact arithmetic in K = Q(s), s = sin 72 deg (minimal polynomial 16 s^4 - 20 s^2 + 5),
and an exact Venn checker for five rectangles given by their corners in K^2.

Library of family_line.py (Proposition 5.2) and check_cells_geometric.py (the separate exact program of
Section 7 that builds the five rectangles from coordinates in Q(s)); it is not run on its own.
The checker intersects the sides directly, builds the plane graph, traces its faces and labels each face at
the midpoint of one of its edges; a midpoint on the boundary of another rectangle raises an error, while a
zero of a side test on the extension of a side (outside the rectangle) is allowed.

Elements of K: tuples of 4 Fractions (coefficients of 1, s, s^2, s^3).  Zero test is exact
(1, s, s^2, s^3 is a basis).  Signs of non-zero elements come from interval arithmetic with s
enclosed in a rational interval of width < 2^-200 (refined further if ever needed).
"""
from fractions import Fraction as Fr
import itertools

ZERO = (Fr(0),) * 4
ONE = (Fr(1), Fr(0), Fr(0), Fr(0))


def K(q):
    return (Fr(q), Fr(0), Fr(0), Fr(0))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def scal(q, x):
    q = Fr(q)
    return tuple(q * a for a in x)


def mul(x, y):
    c = [Fr(0)] * 7
    for i in range(4):
        if x[i] == 0:
            continue
        for j in range(4):
            if y[j]:
                c[i + j] += x[i] * y[j]
    # s^4 = (20 s^2 - 5)/16 ; reduce from the top
    for d in (6, 5, 4):
        if c[d]:
            v = c[d]; c[d] = Fr(0)
            c[d - 2] += v * Fr(20, 16)
            c[d - 4] += v * Fr(-5, 16)
    return tuple(c[:4])


def is_zero(x):
    return all(a == 0 for a in x)


def inv(x):
    """solve x*y = 1 by Gaussian elimination on the multiplication matrix"""
    assert not is_zero(x)
    basis = [tuple(Fr(int(i == j)) for i in range(4)) for j in range(4)]
    cols = [mul(x, b) for b in basis]          # column j = x * s^j
    M = [[cols[j][i] for j in range(4)] + [Fr(int(i == 0))] for i in range(4)]
    for c in range(4):
        p = next(r for r in range(c, 4) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [v / pv for v in M[c]]
        for r in range(4):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return tuple(M[i][4] for i in range(4))


def div(x, y):
    return mul(x, inv(y))


# --- enclosure of s ---
def _p(x):
    return 16 * x ** 4 - 20 * x ** 2 + 5


_LO, _HI = Fr(95, 100), Fr(96, 100)
assert _p(_LO) < 0 < _p(_HI)


def _refine(bits):
    global _LO, _HI
    while _HI - _LO > Fr(1, 2 ** bits):
        m = (_LO + _HI) / 2
        if _p(m) < 0:
            _LO = m
        else:
            _HI = m


_refine(200)
_BITS = 200


def sign(x):
    global _BITS
    if is_zero(x):
        return 0
    while True:
        lo = hi = Fr(0)
        for k, a in enumerate(x):
            if a == 0:
                continue
            pl, ph = _LO ** k, _HI ** k
            if a > 0:
                lo += a * pl; hi += a * ph
            else:
                lo += a * ph; hi += a * pl
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        _BITS += 100
        _refine(_BITS)


def lt(x, y):
    return sign(sub(x, y)) < 0


def to_float(x):
    s = 0.9510565162951535
    return float(sum(float(a) * s ** k for k, a in enumerate(x)))


# --- constants ---
S = (Fr(0), Fr(1), Fr(0), Fr(0))
SQRT5 = (Fr(-5), Fr(0), Fr(8), Fr(0))                    # sqrt5 = 8 s^2 - 5
COS = [ONE, (Fr(-3, 2), Fr(0), Fr(2), Fr(0)), (Fr(1), Fr(0), Fr(-2), Fr(0)), (Fr(1), Fr(0), Fr(-2), Fr(0)), (Fr(-3, 2), Fr(0), Fr(2), Fr(0))]
SIN144 = (Fr(0), Fr(-3), Fr(0), Fr(4))
SIN = [ZERO, S, SIN144, neg(SIN144), neg(S)]
assert is_zero(sub(mul(SQRT5, SQRT5), K(5)))
for k in range(5):
    assert is_zero(sub(add(mul(COS[k], COS[k]), mul(SIN[k], SIN[k])), ONE))
assert sign(SQRT5) > 0 and sign(S) > 0 and sign(SIN144) > 0 and sign(COS[1]) > 0 and sign(COS[2]) < 0


def rot(k, p):
    c, s = COS[k % 5], SIN[k % 5]
    return (sub(mul(c, p[0]), mul(s, p[1])), add(mul(s, p[0]), mul(c, p[1])))


def rectangles(xl, xr, yb, yt):
    """five rotated copies of the axis-parallel rectangle [xl,xr] x [yb,yt]; corners CCW"""
    loc = [(xr, yb), (xr, yt), (xl, yt), (xl, yb)]
    return [[rot(k, p) for p in loc] for k in range(5)]


def cross(u, v):
    return sub(mul(u[0], v[1]), mul(u[1], v[0]))


def venn_check(R):
    """Exact check that the five CCW convex quadrilaterals R form a Venn diagram:
    the union of the boundaries is connected and there are exactly 32 faces with 32 distinct
    membership masks.  Returns (is_venn, number of faces, number of distinct masks, profile)."""
    segs = [(R[k][e], R[k][(e + 1) % 4], k) for k in range(5) for e in range(4)]
    pid = {}
    pts = []

    def P(p):
        if p not in pid:
            pid[p] = len(pts); pts.append(p)
        return pid[p]
    on = [[(K(0), P(s[0])), (K(1), P(s[1]))] for s in segs]
    for a, b in itertools.combinations(range(20), 2):
        if segs[a][2] == segs[b][2]:
            continue
        p, q = segs[a][0], segs[a][1]; r, t = segs[b][0], segs[b][1]
        d1 = (sub(q[0], p[0]), sub(q[1], p[1])); d2 = (sub(t[0], r[0]), sub(t[1], r[1]))
        den = cross(d1, d2)
        if is_zero(den):
            raise ValueError("parallel edges of different rectangles")
        w = (sub(r[0], p[0]), sub(r[1], p[1]))
        nt = cross(w, d2); nu = cross(w, d1)
        sd = sign(den)
        # t = nt/den in [0,1] and u = nu/den in [0,1]
        if sign(nt) * sd < 0 or sign(nu) * sd < 0 or sign(sub(nt, den)) * sd > 0 or sign(sub(nu, den)) * sd > 0:
            continue
        idn = inv(den)
        tt = mul(nt, idn); uu = mul(nu, idn)
        X = (add(p[0], mul(tt, d1[0])), add(p[1], mul(tt, d1[1])))
        i = P(X)
        on[a].append((tt, i)); on[b].append((uu, i))
    import functools
    half = {}
    adj = {i: [] for i in range(len(pts))}
    for s_ in range(20):
        L = sorted(on[s_], key=functools.cmp_to_key(lambda x, y: sign(sub(x[0], y[0]))))
        ids = []
        for _, i in L:
            if not ids or ids[-1] != i:
                ids.append(i)
        for u, v in zip(ids, ids[1:]):
            assert u != v
            if (u, v) in half:
                raise ValueError("overlapping edges")
            half[(u, v)] = (s_, 1); half[(v, u)] = (s_, -1)
            adj[u].append(v); adj[v].append(u)

    def ang_cmp(u):
        def key(v):
            return (sub(pts[v][0], pts[u][0]), sub(pts[v][1], pts[u][1]))

        def upper(d):
            sy = sign(d[1])
            return sy > 0 or (sy == 0 and sign(d[0]) > 0)

        def cmp(v1, v2):
            d1, d2 = key(v1), key(v2)
            h1, h2 = upper(d1), upper(d2)
            if h1 != h2:
                return -1 if h1 else 1
            c = sign(cross(d1, d2))
            return -c
        return cmp
    for u in adj:
        adj[u] = sorted(set(adj[u]), key=functools.cmp_to_key(ang_cmp(u)))
    seen = set(); masks = []
    for he in half:
        if he in seen:
            continue
        cur = he
        while cur not in seen:
            seen.add(cur)
            u, v = cur
            j = adj[v].index(u)
            cur = (v, adj[v][(j - 1) % len(adj[v])])
        u, v = he; s_, dr = half[he]
        m = (scal(Fr(1, 2), add(pts[u][0], pts[v][0])), scal(Fr(1, 2), add(pts[u][1], pts[v][1])))
        mask = 0
        for k in range(5):
            if k == segs[s_][2]:
                if dr == 1:
                    mask |= 1 << k
                continue
            sg = [sign(cross((sub(R[k][(e + 1) % 4][0], R[k][e][0]), sub(R[k][(e + 1) % 4][1], R[k][e][1])),
                             (sub(m[0], R[k][e][0]), sub(m[1], R[k][e][1])))) for e in range(4)]
            if min(sg) == 0:      # no negative test and one zero: the midpoint is on the boundary of R_k
                raise ValueError("edge midpoint on another boundary")
            if all(x > 0 for x in sg):
                mask |= 1 << k
        masks.append(mask)
    # connectivity
    comp = {i: i for i in adj}

    def f(x):
        while comp[x] != x:
            x = comp[x]
        return x
    for (u, v) in half:
        comp[f(u)] = f(v)
    ncomp = len({f(i) for i in adj})
    prof = {}
    for i in range(len(pts)):
        ks = {segs[s_][2] for s_ in range(20) if any(pid_ == i for _, pid_ in on[s_])}
        prof[len(ks)] = prof.get(len(ks), 0) + 1
    ok = ncomp == 1 and len(masks) == 32 and len(set(masks)) == 32
    return ok, len(masks), len(set(masks)), dict(sorted(prof.items()))

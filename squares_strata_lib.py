# squares_strata_lib.py -- library of squares_strata.py (Theorem A, first program of Section 7); it is not
# run on its own.  Exact machinery for symmetric 5-diagrams of rotated copies of a convex polygon whose
# edge normals are multiples of 18 degrees (squares, rectangles, 20-gons).
#
# Field: K = Q(sqrt5)(s), s = sin 72 deg = cos 18 deg, s^2 = (5+sqrt5)/8.  Every cos/sin of a multiple of
# 18 degrees lies in K.  Elements are exact (Fractions); signs are decided exactly (no floating point).
#
# Contents
#   F, K arithmetic with exact sign
#   trig table C[j], S[j] = cos, sin of 18j degrees (j mod 20)
#   backend(): planar map from ordered vertex lists along segments -> faces, membership, Venn test
#   frontB(): exact-coordinate arrangement of general polygons (edge normal index j, offset h in K)
#   family(): lines of the 5 rotated copies of a rectangle [-r,r]x[-1,1] about P, offsets linear in P
#   triple forms D(a,b,c) as linear forms in P; frontA(): arrangement from the sign vector only
from fractions import Fraction as Fr
from functools import cmp_to_key
import itertools, math

# ---------------- F = Q(sqrt5): pairs (a,b) = a + b*sqrt5 ----------------
def fadd(x, y): return (x[0] + y[0], x[1] + y[1])
def fsub(x, y): return (x[0] - y[0], x[1] - y[1])
def fmul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def fneg(x): return (-x[0], -x[1])
def fsign(x):
    a, b = x
    sa = (a > 0) - (a < 0); sb = (b > 0) - (b < 0)
    if sb == 0: return sa
    if sa == 0: return sb
    if sa == sb: return sa
    t = a * a - 5 * b * b          # sign(|a| - |b| sqrt5)
    st = (t > 0) - (t < 0)
    return sa * st
def finv(x):
    a, b = x
    n = a * a - 5 * b * b
    if n == 0: raise ZeroDivisionError
    return (a / n, -b / n)
F0 = (Fr(0), Fr(0)); F1 = (Fr(1), Fr(0))
S2 = (Fr(5, 8), Fr(1, 8))        # s^2 = (5+sqrt5)/8

# ---------------- K: pairs (u,v) of F = u + v*s ----------------
def kadd(x, y): return (fadd(x[0], y[0]), fadd(x[1], y[1]))
def ksub(x, y): return (fsub(x[0], y[0]), fsub(x[1], y[1]))
def kneg(x): return (fneg(x[0]), fneg(x[1]))
def kmul(x, y):
    u1, v1 = x; u2, v2 = y
    return (fadd(fmul(u1, u2), fmul(fmul(v1, v2), S2)), fadd(fmul(u1, v2), fmul(u2, v1)))
def ksign(x):
    u, v = x
    su = fsign(u); sv = fsign(v)
    if sv == 0: return su
    if su == 0: return sv
    if su == sv: return su
    t = fsub(fmul(u, u), fmul(fmul(v, v), S2))   # sign(|u| - |v| s)
    return su * fsign(t)
def kinv(x):
    u, v = x
    n = fsub(fmul(u, u), fmul(fmul(v, v), S2))
    ni = finv(n)
    return (fmul(u, ni), fneg(fmul(v, ni)))
def kdiv(x, y): return kmul(x, kinv(y))
def kq(q): return ((Fr(q), Fr(0)), F0)
K0 = kq(0); K1 = kq(1)
def kiszero(x): return x[0][0] == 0 and x[0][1] == 0 and x[1][0] == 0 and x[1][1] == 0
SQ5 = math.sqrt(5.0); SF = math.sin(math.radians(72))
def kfloat(x):
    (a, b), (c, d) = x
    return float(a) + float(b) * SQ5 + (float(c) + float(d) * SQ5) * SF
def kcmp(x, y): return ksign(ksub(x, y))
def kkey(x): return (x[0][0], x[0][1], x[1][0], x[1][1])

# ---------------- trig table for multiples of 18 degrees ----------------
SIN72 = (F0, F1)                                   # s
COS72 = ((Fr(-1, 4), Fr(1, 4)), F0)                # (sqrt5 - 1)/4
COS18 = SIN72; SIN18 = COS72
C = [None] * 20; S = [None] * 20
C[0], S[0] = K1, K0
for j in range(1, 21):
    c, s_ = C[j - 1], S[j - 1]
    nc = ksub(kmul(c, COS18), kmul(s_, SIN18)); ns = kadd(kmul(s_, COS18), kmul(c, SIN18))
    if j == 20:
        assert kiszero(ksub(nc, K1)) and kiszero(ns), "trig table does not close"
    else:
        C[j], S[j] = nc, ns
for j in range(20):
    assert abs(kfloat(C[j]) - math.cos(math.radians(18 * j))) < 1e-12
    assert abs(kfloat(S[j]) - math.sin(math.radians(18 * j))) < 1e-12
    assert kiszero(ksub(kadd(kmul(C[j], C[j]), kmul(S[j], S[j])), K1))

def sin_idx(j): return S[j % 20]
def cos_idx(j): return C[j % 20]
def sinsign_idx(j):
    j %= 20
    return 0 if j in (0, 10) else (1 if j < 10 else -1)

# ---------------- backend: planar map ----------------
def backend(segs, npoly):
    """segs: list of (poly, dirdeg, [vertex keys in order along the direction dirdeg]).
    Returns dict with V, E, F, connected, faces (list of membership bitmasks), venn flag."""
    vid = {}
    def gid(k):
        if k not in vid: vid[k] = len(vid)
        return vid[k]
    he_from = []; he_to = []; he_ang = []; he_poly = []; he_fwd = []
    for (poly, ang, keys) in segs:
        ids = [gid(k) for k in keys]
        for i in range(len(ids) - 1):
            u, v = ids[i], ids[i + 1]
            if u == v: raise ValueError("zero length edge")
            he_from += [u, v]; he_to += [v, u]; he_ang += [ang % 360, (ang + 180) % 360]
            he_poly += [poly, poly]; he_fwd += [True, False]
    nV = len(vid); nH = len(he_from); nE = nH // 2
    out = [[] for _ in range(nV)]
    for h in range(nH): out[he_from[h]].append((he_ang[h], h))
    pos = [0] * nH
    for v in range(nV):
        out[v].sort()
        angs = [a for a, _ in out[v]]
        if len(set(angs)) != len(angs): raise ValueError("overlapping half-edges at a vertex")
        for i, (_, h) in enumerate(out[v]): pos[h] = i
    twin = lambda h: h ^ 1
    nxt = [0] * nH
    for h in range(nH):
        t = twin(h); v = he_to[h]; lst = out[v]
        nxt[h] = lst[(pos[t] - 1) % len(lst)][1]
    face = [-1] * nH; nF = 0
    for h in range(nH):
        if face[h] < 0:
            g = h
            while face[g] < 0:
                face[g] = nF; g = nxt[g]
            nF += 1
    # connectivity of the graph
    adj = [[] for _ in range(nV)]
    for h in range(nH): adj[he_from[h]].append(he_to[h])
    seen = [False] * nV; stack = [0] if nV else []
    if nV: seen[0] = True
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if not seen[y]: seen[y] = True; stack.append(y)
    connected = all(seen)
    res = dict(V=nV, E=nE, F=nF, connected=connected)
    if not connected:
        res.update(faces=None, venn=False, reason="boundary union disconnected")
        return res
    assert nV - nE + nF == 2, "Euler fails"
    mem = [0] * nF
    for k in range(npoly):
        par = list(range(nF))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for h in range(0, nH, 2):
            if he_poly[h] != k:
                a, b = find(face[h]), find(face[h + 1])
                if a != b: par[a] = b
        lab = {}
        for h in range(nH):
            if he_poly[h] == k:
                r = find(face[h]); val = 1 if he_fwd[h] else 0
                if lab.setdefault(r, val) != val: raise ValueError("inconsistent membership")
        for f in range(nF):
            r = find(f)
            if r not in lab: raise ValueError("unlabelled component")
            if lab[r]: mem[f] |= 1 << k
    pats = set(mem)
    res.update(faces=sorted(mem), npat=len(pats), venn=(nF == 2 ** npoly and len(pats) == 2 ** npoly))
    return res

# ---------------- front B: exact coordinates ----------------
def frontB(polys):
    """polys: list of polygons; polygon = list of (j, h) in ccw order: edge line {z : n_j . z = h},
    n_j = (cos 18j, sin 18j), h in K.  Polygons must be convex, edges in ccw order of normals."""
    lines = []
    for p, P in enumerate(polys):
        m = len(P)
        for i, (j, h) in enumerate(P):
            lines.append(dict(poly=p, j=j % 20, h=h, prev=None, nxt=None, idx=i, m=m))
    base = 0; owner = []
    for p, P in enumerate(polys):
        m = len(P)
        for i in range(m):
            L = lines[base + i]; L['prev'] = base + (i - 1) % m; L['nxt'] = base + (i + 1) % m
        base += m
    def lam(a, b):
        A, B = lines[a], lines[b]
        d = (B['j'] - A['j']) % 20
        sab = sin_idx(d); cab = cos_idx(d)
        return kdiv(ksub(B['h'], kmul(A['h'], cab)), sab)
    def point(a, l):
        A = lines[a]
        n = (cos_idx(A['j']), sin_idx(A['j'])); v = (kneg(sin_idx(A['j'])), cos_idx(A['j']))
        return (kadd(kmul(A['h'], n[0]), kmul(l, v[0])), kadd(kmul(A['h'], n[1]), kmul(l, v[1])))
    nl = len(lines)
    # collinear overlap check
    for a in range(nl):
        for b in range(a + 1, nl):
            A, B = lines[a], lines[b]
            if A['poly'] != B['poly'] and (B['j'] - A['j']) % 10 == 0:
                same = (B['j'] == A['j'] and kiszero(ksub(A['h'], B['h']))) or \
                       (B['j'] != A['j'] and kiszero(kadd(A['h'], B['h'])))
                if same: raise ValueError("collinear edges of different polygons")
    seglam = {}
    for a in range(nl):
        A = lines[a]
        seglam[a] = (lam(a, A['prev']), lam(a, A['nxt']))
        assert kcmp(seglam[a][0], seglam[a][1]) < 0
    segs = []
    for a in range(nl):
        A = lines[a]; lo, hi = seglam[a]
        pts = [(lo, None), (hi, None)]
        for b in range(nl):
            B = lines[b]
            if B['poly'] == A['poly'] or (B['j'] - A['j']) % 10 == 0: continue
            l = lam(a, b)
            if kcmp(l, lo) < 0 or kcmp(l, hi) > 0: continue
            lb = lam(b, a); blo, bhi = seglam[b]
            if kcmp(lb, blo) < 0 or kcmp(lb, bhi) > 0: continue
            pts.append((l, b))
        pts.sort(key=cmp_to_key(lambda x, y: kcmp(x[0], y[0])))
        keys = []
        for l, _ in pts:
            pt = point(a, l); key = (kkey(pt[0]), kkey(pt[1]))
            if not keys or keys[-1] != key: keys.append(key)
        segs.append((A['poly'], 18 * A['j'] + 90, keys))
    return backend(segs, len(polys))

# ---------------- the rectangle family ----------------
# Base rectangle R = [-r,r] x [-1,1], edges m=0..3 with outward normals at 0,90,180,270 deg (index 5m),
# half-widths (r,1,r,1).  Copy k = rotation of R about P=(x,y) by 72k deg (index 4k).
# Line (k,m): normal index j = 5m + 4k, offset h = w_m + (n_j - n_{5m}) . P  (linear in P).
# A linear form in P is a triple (alpha, beta, gamma) in K^3 meaning alpha + beta*x + gamma*y.
def family_lines(r):
    r = Fr(r)
    w = [r, Fr(1), r, Fr(1)]
    L = []
    for k in range(5):
        for m in range(4):
            j = (5 * m + 4 * k) % 20; j0 = 5 * m
            L.append(dict(k=k, m=m, j=j, h=(kq(w[m]), ksub(C[j], C[j0]), ksub(S[j], S[j0]))))
    return L

def form_scale(f, c): return tuple(kmul(t, c) for t in f)
def form_add(f, g): return tuple(kadd(a, b) for a, b in zip(f, g))
def form_eval(f, P): return kadd(f[0], kadd(kmul(f[1], P[0]), kmul(f[2], P[1])))

def triple_form(L, a, b, c):
    """D(a,b,c) = h_a s_bc - h_b s_ac + h_c s_ab, s_xy = sin(phi_y - phi_x); a linear form in P."""
    ja, jb, jc = L[a]['j'], L[b]['j'], L[c]['j']
    f = form_scale(L[a]['h'], sin_idx(jc - jb))
    f = form_add(f, form_scale(L[b]['h'], kneg(sin_idx(jc - ja))))
    f = form_add(f, form_scale(L[c]['h'], sin_idx(jb - ja)))
    return f

def canon(f):
    """Return (canonical form, multiplier sign) with f = pivot * canon, mult = sign(pivot);
    or (None, constant sign) if f is constant."""
    if not kiszero(f[1]): piv = f[1]
    elif not kiszero(f[2]): piv = f[2]
    else: return None, ksign(f[0])
    ip = kinv(piv)
    g = tuple(kmul(t, ip) for t in f)
    return g, ksign(piv)

def family_events(r):
    """All triples of the 20 lines -> distinct event lines.  Returns (L, events, tab) where
    events = list of canonical forms, tab[(a,b,c) sorted] = ('e', idx, mult) or ('c', sign)."""
    L = family_lines(r)
    events = []; eidx = {}; tab = {}
    for (a, b, c) in itertools.combinations(range(20), 3):
        f = triple_form(L, a, b, c)
        g, m = canon(f)
        if g is None:
            tab[(a, b, c)] = ('c', m)
        else:
            key = tuple(kkey(t) for t in g)
            if key not in eidx:
                eidx[key] = len(events); events.append(g)
            tab[(a, b, c)] = ('e', eidx[key], m)
    return L, events, tab

def _perm_sign(t):
    s = 1; t = list(t)
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]: s = -s
    return s

def make_Dsign(tab):
    def Dsign(sigma, a, b, c):
        t = (a, b, c); st = tuple(sorted(t)); ps = _perm_sign(t)
        e = tab[st]
        if e[0] == 'c': return ps * e[1]
        return ps * e[2] * sigma[e[1]]
    return Dsign

def frontA(L, tab, sigma, Dsign=None):
    """Arrangement of the 20 lines from the sign vector sigma of the event forms only."""
    if Dsign is None: Dsign = make_Dsign(tab)
    n = 20
    def par(a, b): return (L[a]['j'] - L[b]['j']) % 10 == 0
    def own(a, d):  # adjacent line of the same square: d=-1 prev (segment start), +1 next (segment end)
        k, m = L[a]['k'], L[a]['m']
        return 4 * k + (m + d) % 4
    def cmp_on(a):
        ja = L[a]['j']
        def cmp(b, c):
            if b == c: return 0
            sab = sinsign_idx(L[b]['j'] - ja); sac = sinsign_idx(L[c]['j'] - ja)
            return -Dsign(sigma, a, b, c) * sab * sac
        return cmp
    order = {}; blocks = {}; where = {}
    for a in range(n):
        others = [b for b in range(n) if b != a and not par(a, b)]
        cmp = cmp_on(a)
        others.sort(key=cmp_to_key(cmp))
        bl = []
        for b in others:
            if bl and cmp(bl[-1][0], b) == 0: bl[-1].append(b)
            else: bl.append([b])
        blocks[a] = bl
        where[a] = {}
        for i, B in enumerate(bl):
            for b in B: where[a][b] = i
    def on_segment(a, b):  # is the point (a meet b) on the closed segment of a?
        i = where[a][b]
        return where[a][own(a, -1)] <= i <= where[a][own(a, 1)]
    segs = []
    for a in range(n):
        lo = where[a][own(a, -1)]; hi = where[a][own(a, 1)]
        assert lo < hi
        keys = []
        for i in range(lo, hi + 1):
            B = blocks[a][i]
            isv = (i == lo or i == hi)
            if not isv:
                for b in B:
                    if L[b]['k'] != L[a]['k'] and on_segment(b, a):
                        isv = True; break
            if isv: keys.append(frozenset(B + [a]))
        segs.append((L[a]['k'], 18 * L[a]['j'] + 90, keys))
    return backend(segs, 5)

def polys_at(r, P):
    """Exact polygons (for front B) of the rectangle family at P (pair of K elements)."""
    L = family_lines(r)
    polys = []
    for k in range(5):
        polys.append([(L[4 * k + m]['j'], form_eval(L[4 * k + m]['h'], P)) for m in range(4)])
    return polys

def sigma_at(events, P):
    return tuple(ksign(form_eval(f, P)) for f in events)

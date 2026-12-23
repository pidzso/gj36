"""polygon_arrangement: exact rational arrangement of convex polygons, Venn test.

Establishes: Proposition 6.1 from the parameters of Table 1 (mode congruent: the squares are built from the
centres z_i and parameters t_i, checked to be congruent squares with squared side 19881/20000, no two parallel;
30 crossings with counts 4,2,6,2,2,4,2,4,2,2 for the pairs 01,...,34; 32 faces, 32 labels; smallest bounded face
area 2.6e-4) and the diagram of Table 2 (mode integer, reads diagrams/integer_squares.txt).  It is the second
program for Theorem D in Section 7, written independently of verify_venn_faces.py, and the library of
face_witnesses.py.
Usage: python polygon_arrangement.py <mode>   modes: congruent, integer, controls      (each under 5 s)
"""
import sys, os, itertools, functools, math, json
from fractions import Fraction as F

def cross(a, b): return a[0]*b[1] - a[1]*b[0]
def sub(a, b): return (a[0]-b[0], a[1]-b[1])
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def dot(a, b): return a[0]*b[0] + a[1]*b[1]

def signed_area(P):
    return sum(cross(P[k], P[(k+1) % len(P)]) for k in range(len(P))) / 2

def orient_ccw(P):
    a = signed_area(P)
    assert a != 0
    return list(P) if a > 0 else list(reversed(P))

def is_strictly_convex_ccw(P):
    n = len(P)
    return all(cross(sub(P[(k+1) % n], P[k]), sub(P[(k+2) % n], P[(k+1) % n])) > 0 for k in range(n))

def inside_convex(p, P):  # strict interior of CCW convex polygon
    n = len(P)
    return all(cross(sub(P[(k+1) % n], P[k]), sub(p, P[k])) > 0 for k in range(n))

class Degenerate(Exception): pass

def angle_cmp(u, v):
    def half(w): return 0 if (w[1] > 0 or (w[1] == 0 and w[0] > 0)) else 1
    hu, hv = half(u), half(v)
    if hu != hv: return hu - hv
    c = cross(u, v)
    return -1 if c > 0 else (1 if c < 0 else 0)

def analyse(polys, verbose=True):
    """polys: list of lists of Fraction points. Returns dict; raises Degenerate on non-simple."""
    n = len(polys)
    P = [orient_ccw(p) for p in polys]
    for i, p in enumerate(P):
        if not is_strictly_convex_ccw(p): raise Degenerate(f"poly {i} not strictly convex")
    # all segment pairs
    cuts = [dict() for _ in range(n)]  # poly -> {seg index: [(param, point)]}
    pts = {}
    paircount = {}
    for i, j in itertools.combinations(range(n), 2):
        cnt = 0
        for a in range(len(P[i])):
            A, B = P[i][a], P[i][(a+1) % len(P[i])]
            d1 = sub(B, A)
            for b in range(len(P[j])):
                C, D = P[j][b], P[j][(b+1) % len(P[j])]
                d2 = sub(D, C)
                den = cross(d1, d2)
                if den == 0:
                    if cross(sub(C, A), d1) == 0:
                        # collinear: overlap test via projection
                        L = dot(d1, d1)
                        s0, s1 = dot(sub(C, A), d1)/L, dot(sub(D, A), d1)/L
                        lo, hi = min(s0, s1), max(s0, s1)
                        if hi >= 0 and lo <= 1: raise Degenerate(f"collinear overlap/touch polys {i},{j}")
                    continue
                s = cross(sub(C, A), d2) / den
                t = cross(sub(C, A), d1) / den
                if 0 <= s <= 1 and 0 <= t <= 1:
                    if s in (0, 1) or t in (0, 1): raise Degenerate(f"corner contact polys {i},{j}")
                    X = (A[0]+s*d1[0], A[1]+s*d1[1])
                    if X in pts: raise Degenerate(f"triple point {X}")
                    pts[X] = (i, j)
                    cuts[i].setdefault(a, []).append((s, X))
                    cuts[j].setdefault(b, []).append((t, X))
                    cnt += 1
        paircount[(i, j)] = cnt
    # arcs
    halfedges = []  # (start, end, polyline, poly, forward)
    for i in range(n):
        seq = []  # sequence of ('x', X) or ('c', corner) in CCW order
        for a in range(len(P[i])):
            seq.append(('c', P[i][a]))
            for s, X in sorted(cuts[i].get(a, [])):
                seq.append(('x', X))
        xs = [k for k, e in enumerate(seq) if e[0] == 'x']
        if not xs: raise Degenerate(f"poly {i} has no crossing (union not connected)")
        m = len(seq)
        for q in range(len(xs)):
            k0 = xs[q]; k1 = xs[(q+1) % len(xs)]
            line = [seq[k0][1]]
            k = (k0+1) % m
            while True:
                line.append(seq[k][1])
                if k == k1: break
                k = (k+1) % m
            halfedges.append((line[0], line[-1], line, i, True))
            halfedges.append((line[-1], line[0], list(reversed(line)), i, False))
    H = len(halfedges)
    twin = [h ^ 1 for h in range(H)]
    out = {}
    for h, he in enumerate(halfedges):
        out.setdefault(he[0], []).append(h)
    for v, lst in out.items():
        if len(lst) != 4: raise Degenerate(f"vertex degree {len(lst)}")
        lst.sort(key=functools.cmp_to_key(lambda x, y: angle_cmp(sub(halfedges[x][2][1], v), sub(halfedges[y][2][1], v))))
        # all four directions distinct
        for x, y in zip(lst, lst[1:]):
            if angle_cmp(sub(halfedges[x][2][1], v), sub(halfedges[y][2][1], v)) == 0: raise Degenerate("tangency")
    def nxt(h):
        v = halfedges[h][1]
        lst = out[v]
        k = lst.index(twin[h])
        return lst[(k-1) % 4]
    # connectivity via union-find on vertices
    par = {v: v for v in out}
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for he in halfedges: par[find(he[0])] = find(he[1])
    comps = len({find(v) for v in out})
    # faces
    seen = [False]*H
    faces = []
    for h0 in range(H):
        if seen[h0]: continue
        cyc = []; h = h0
        while not seen[h]:
            seen[h] = True; cyc.append(h); h = nxt(h)
        assert h == h0
        faces.append(cyc)
    def pattern_of(h):
        st, en, line, i, fwd = halfedges[h]
        mid = ((line[0][0]+line[1][0])/2, (line[0][1]+line[1][1])/2)
        pat = []
        for j in range(n):
            pat.append(fwd if j == i else inside_convex(mid, P[j]))
        return tuple(int(b) for b in pat)
    finfo = []
    for cyc in faces:
        pats = {pattern_of(h) for h in cyc}
        if len(pats) != 1: raise Degenerate("inconsistent face pattern")
        poly = []
        for h in cyc: poly.extend(halfedges[h][2][:-1])
        area = signed_area(poly)
        finfo.append({'pattern': pats.pop(), 'area': area, 'boundary': poly, 'nedges': len(cyc)})
    V = len(out); E = H // 2; Fc = len(faces)
    outer = [f for f in finfo if f['area'] < 0]
    pats = [f['pattern'] for f in finfo]
    res = {'n': n, 'V': V, 'E': E, 'F': Fc, 'components': comps, 'euler_ok': V - E + Fc == 1 + comps,
           'outer_faces': len(outer), 'outer_pattern': outer[0]['pattern'] if len(outer) == 1 else None,
           'distinct_patterns': len(set(pats)), 'paircount': paircount, 'points': pts, 'faces': finfo, 'polys': P}
    res['venn'] = (comps == 1 and Fc == 2**n and len(set(pats)) == 2**n)
    if verbose:
        print(f"n={n} V={V} E={E} F={Fc} comps={comps} Euler(V-E+F=1+C)={res['euler_ok']} outer={len(outer)} "
              f"outerpat={res['outer_pattern']} distinct={len(set(pats))} VENN={res['venn']}")
    return res

# ---------- data ----------
def square_from(c, t, h):
    w = (h*(1-t*t)/(1+t*t), h*2*t/(1+t*t))
    Jw = (-w[1], w[0])
    return [add(c, w), add(c, Jw), sub(c, w), sub(c, Jw)]

TABLE1 = [((-149, 22), 5668), ((-108, 89), -848), ((-48, 109), -214), ((-136, 49), 133), ((-83, -100), 104)]
def congruent_squares():
    h = F(141, 200)
    return [square_from((F(x, 200), F(y, 200)), F(t, 200), h) for (x, y), t in TABLE1]

def integer_squares():
    S = []
    for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "diagrams", "integer_squares.txt")):
        if line.strip():
            S.append([tuple(F(int(v)) for v in tok.split(',')) for tok in line.split()])
    return S

def square_checks(S):
    side2 = []; dirs = []
    for k, Q in enumerate(S):
        Q = orient_ccw(Q)
        e = [sub(Q[(m+1) % 4], Q[m]) for m in range(4)]
        L = [dot(x, x) for x in e]
        ok = len(set(L)) == 1 and all(dot(e[m], e[(m+1) % 4]) == 0 for m in range(4))
        print(f"  square {k}: is_square={ok} side^2={L[0]} ~ side={math.sqrt(L[0]):.6f} edge dir={e[0]}")
        side2.append(L[0]); dirs.append(e[0])
    print(f"  congruent={len(set(side2)) == 1}")
    par = [(a, b) for a, b in itertools.combinations(range(len(S)), 2)
           if cross(dirs[a], dirs[b]) == 0 or dot(dirs[a], dirs[b]) == 0]
    print(f"  parallel pairs (same orientation mod 90deg): {par}")

def report(res, show_points=False):
    print("  pair crossing counts:", {f"{i}{j}": c for (i, j), c in res['paircount'].items()})
    if show_points:
        for X, (i, j) in sorted(res['points'].items(), key=lambda kv: (kv[1], kv[0])):
            print(f"  X {i}{j}: ({X[0]}, {X[1]})  ~ ({float(X[0]):.6f}, {float(X[1]):.6f})")
    bounded = [f for f in res['faces'] if f['area'] > 0]
    m = min(bounded, key=lambda f: f['area'])
    print(f"  smallest bounded face area={float(m['area']):.3e} pattern={m['pattern']}")

def regular_on_circle(cx, cy, r, m):
    # exact rational points on a circle via t=tan(theta/2) rational approximations
    pts = []
    for k in range(m):
        th = 2*math.pi*(k+0.5)/m
        t = F(math.tan(th/2)).limit_denominator(1000)
        pts.append((cx + r*(1-t*t)/(1+t*t), cy + r*2*t/(1+t*t)))
    pts.sort(key=lambda p: math.atan2(float(p[1]-cy), float(p[0]-cx)))
    return pts

def ellipse_poly(cx, cy, a, b, rot_t, m):
    ct, st = (1-rot_t*rot_t)/(1+rot_t*rot_t), 2*rot_t/(1+rot_t*rot_t)
    pts = []
    for p in regular_on_circle(0, 0, 1, m):
        x, y = a*p[0], b*p[1]
        pts.append((cx + ct*x - st*y, cy + st*x + ct*y))
    return pts

def run(name, polys, expect):
    try:
        r = analyse(polys, verbose=False)
        got = r['venn']
        print(f"[{name}] V={r['V']} F={r['F']} distinct={r['distinct_patterns']} venn={got} expected={expect} -> {'OK' if got == expect else 'MISMATCH'}")
    except Degenerate as e:
        print(f"[{name}] degenerate: {e} expected={expect} -> {'OK' if expect is False else 'MISMATCH'}")

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "congruent":
        S = congruent_squares(); square_checks(S); r = analyse(S); report(r, show_points=True)
    elif mode == "integer":
        S = integer_squares(); square_checks(S); r = analyse(S); report(r, show_points=True)
    elif mode == "controls":
        s3 = F(866, 1000)
        run("3 circles (24-gons), standard", [regular_on_circle(F(0), F(0), F(1), 24), regular_on_circle(F(1), F(0), F(1), 24),
                                              regular_on_circle(F(1, 2), s3, F(1), 24)], True)
        run("3 circles, one far away", [regular_on_circle(F(0), F(0), F(1), 24), regular_on_circle(F(1), F(0), F(1), 24),
                                        regular_on_circle(F(9), s3, F(1), 24)], False)
        run("3 circles collinear centres 0,1,2", [regular_on_circle(F(k), F(0), F(1), 24) for k in range(3)], False)
        t45 = F(41421356, 100000000)  # ~tan(22.5deg): rotation ~45deg
        tm45 = -t45
        E4 = [ellipse_poly(F(35, 100), F(47, 100), F(72, 100), F(45, 100), t45, 48),
              ellipse_poly(F(50, 100), F(57, 100), F(72, 100), F(45, 100), t45, 48),
              ellipse_poly(F(50, 100), F(57, 100), F(72, 100), F(45, 100), tm45, 48),
              ellipse_poly(F(65, 100), F(47, 100), F(72, 100), F(45, 100), tm45, 48)]
        run("4 ellipses (VennDiagram-style)", E4, None)
        S = congruent_squares()
        Sm = [list(q) for q in S]; Sm[0] = [add(p, (F(1, 2), F(0))) for p in Sm[0]]
        run("congruent diagram with square 0 translated (1/2,0)", Sm, False)
        for k in range(5):
            Sm = [list(q) for q in S]; Sm[k] = [add(p, (F(1, 2), F(0))) for p in Sm[k]]
            run(f"congruent diagram with square {k} translated (1/2,0)", Sm, False)
        # same orientation: all with t of square 0
        h = F(141, 200)
        Ssame = [square_from((F(x, 200), F(y, 200)), F(5668, 200), h) for (x, y), t in TABLE1]
        run("congruent diagram centres, all same orientation", Ssame, False)
        Sax = [square_from((F(x, 200), F(y, 200)), F(0), h) for (x, y), t in TABLE1]
        run("congruent diagram centres, all axis-parallel diamonds", Sax, False)
        # 4 of 5 squares (should not be Venn for 4: 16 patterns? just report)
        for k in range(5):
            try:
                r = analyse([q for m, q in enumerate(S) if m != k], verbose=False)
                print(f"[congruent diagram minus square {k}] F={r['F']} distinct={r['distinct_patterns']} venn={r['venn']}")
            except Degenerate as e:
                print(f"[congruent diagram minus square {k}] degenerate {e}")

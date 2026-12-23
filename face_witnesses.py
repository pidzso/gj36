"""face_witnesses: witness points for every face of the diagram of five congruent squares (Table 1): one exact
rational point per pattern, verified exactly, chosen to (approximately) maximise distance to the nearest
boundary; distance exact-squared then sqrt.  The face areas are exact (from polygon_arrangement.py).

Supports: the sizes of the faces after Proposition 6.1 (smallest face area 2.6e-4) and the labelled points of
Figure 5.  The distance printed for a face is the distance from its witness point to the boundary, a lower bound
for the radius of the largest disc in the face found by a floating-point grid search; it is not an upper bound.
Usage: python face_witnesses.py     (about 1 min)"""
import importlib.util, math, os
import numpy as np
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("v", os.path.join(os.path.dirname(os.path.abspath(__file__)), "polygon_arrangement.py"))
v = importlib.util.module_from_spec(spec); spec.loader.exec_module(v)

res = v.analyse(v.congruent_squares(), verbose=False)
P = res['polys']; n = len(P)
segs = [(P[i][k], P[i][(k+1) % 4]) for i in range(n) for k in range(4)]
fsegs = np.array([[float(a[0]), float(a[1]), float(b[0]), float(b[1])] for a, b in segs])

def fl_codes_dist(X, Y):
    code = np.zeros(X.shape, np.int64)
    for i, p in enumerate(P):
        ins = np.ones(X.shape, bool)
        for k in range(4):
            A = p[k]; B = p[(k+1) % 4]
            ax, ay, bx, by = map(float, (A[0], A[1], B[0], B[1]))
            ins &= (bx-ax)*(Y-ay) - (by-ay)*(X-ax) > 0
        code |= ins.astype(np.int64) << i
    d = np.full(X.shape, np.inf)
    for ax, ay, bx, by in fsegs:
        dx, dy = bx-ax, by-ay
        t = np.clip(((X-ax)*dx + (Y-ay)*dy)/(dx*dx+dy*dy), 0, 1)
        d = np.minimum(d, np.hypot(X-ax-t*dx, Y-ay-t*dy))
    return code, d

def exact_d2(p):
    best = None
    for a, b in segs:
        d = v.sub(b, a); t = v.dot(v.sub(p, a), d) / v.dot(d, d)
        t = min(max(t, F(0)), F(1))
        q = (a[0]+t*d[0], a[1]+t*d[1]); e = v.sub(p, q); dd = v.dot(e, e)
        best = dd if best is None or dd < best else best
    return best

rows = []
for f in res['faces']:
    pat = f['pattern']; c = sum(b << i for i, b in enumerate(pat))
    if f['area'] < 0:
        p = (F(-2), F(-2)); rows.append((pat, p, exact_d2(p), f['area'])); continue
    bx = [float(q[0]) for q in f['boundary']]; by = [float(q[1]) for q in f['boundary']]
    lo_x, hi_x, lo_y, hi_y = min(bx), max(bx), min(by), max(by)
    best = None
    for rnd in range(4):
        X, Y = np.meshgrid(np.linspace(lo_x, hi_x, 401), np.linspace(lo_y, hi_y, 401))
        code, d = fl_codes_dist(X, Y)
        d = np.where(code == c, d, -1)
        k = np.unravel_index(np.argmax(d), d.shape)
        if d[k] <= 0: break
        best = (X[k], Y[k]); sx = (hi_x-lo_x)/100; sy = (hi_y-lo_y)/100
        lo_x, hi_x, lo_y, hi_y = best[0]-sx, best[0]+sx, best[1]-sy, best[1]+sy
    assert best is not None, pat
    for den in (10**4, 10**5, 10**6, 10**8):
        p = (F(best[0]).limit_denominator(den), F(best[1]).limit_denominator(den))
        if tuple(int(v.inside_convex(p, P[j])) for j in range(n)) == pat: break
    else: raise SystemExit("no exact witness for " + str(pat))
    rows.append((pat, p, exact_d2(p), f['area']))

rows.sort()
for pat, p, d2, area in rows:
    print(f"{''.join(map(str, pat))}  witness ({p[0]}, {p[1]}) ~ ({float(p[0]):.6f}, {float(p[1]):.6f})  dist {math.sqrt(d2):.3e}  face area {float(area):.3e}")
b = [r for r in rows if r[3] > 0]
m = min(b, key=lambda r: r[2]); a = min(b, key=lambda r: r[3])
print(f"smallest witness distance {math.sqrt(m[2]):.4e} (pattern {''.join(map(str, m[0]))}); smallest face area {float(a[3]):.4e} (pattern {''.join(map(str, a[0]))}) exact {a[3]}")

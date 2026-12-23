# figure_walls.py: coordinates for Figure 1 (floating point, from the paper's formulas; for drawing only).
# Mode arr: the 160 walls in the plane a = 1, the number of them that meet the triangle
# 0 <= Y <= X <= 1/2 in a segment (51; exact count by squares_strata.py 1 tri), and the TikZ segments of Figure 1.
# Mode walls: the number of distinct walls in the planes a = 1 and a = 1.5.
# Usage: python figure_walls.py arr     (under 1 s)
import math, itertools, sys

def rot(p, deg):
    c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))
    return (c * p[0] - s * p[1], s * p[0] + c * p[1])

U = [(1, 0), (0, 1), (-1, 0), (0, -1)]
N = [rot(U[e], 72 * k) for k in range(5) for e in range(4)]  # line 4k+e

def offsets(X, Y, a):
    return [X + a / 2, Y + 0.5, a / 2 - X, 0.5 - Y]

def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]

def D(i, j, k, X, Y, a):
    h = offsets(X, Y, a)
    hi, hj, hk = h[i % 4], h[j % 4], h[k % 4]
    return hi * cross(N[j], N[k]) + hj * cross(N[k], N[i]) + hk * cross(N[i], N[j])

def parallel(i, j):
    return abs(cross(N[i], N[j])) < 1e-12

def walls(a):
    out = []
    for i, j, k in itertools.combinations(range(20), 3):
        if parallel(i, j) or parallel(i, k) or parallel(j, k):
            continue
        c0 = D(i, j, k, 0, 0, a)
        cx = D(i, j, k, 1, 0, a) - c0
        cy = D(i, j, k, 0, 1, a) - c0
        if abs(cx) < 1e-12 and abs(cy) < 1e-12:
            continue
        nrm = math.hypot(cx, cy)
        v = (cx / nrm, cy / nrm, c0 / nrm)
        if v[0] < -1e-12 or (abs(v[0]) < 1e-12 and v[1] < 0):
            v = (-v[0], -v[1], -v[2])
        out.append(v)
    uniq = []
    for v in out:
        if not any(max(abs(v[t] - w[t]) for t in range(3)) < 1e-9 for w in uniq):
            uniq.append(v)
    return uniq

def clip_triangle(line, tri):
    # line: cx X + cy Y + c0 = 0; return segment inside convex polygon tri
    cx, cy, c0 = line
    pts = []
    m = len(tri)
    for t in range(m):
        p, q = tri[t], tri[(t + 1) % m]
        fp = cx * p[0] + cy * p[1] + c0
        fq = cx * q[0] + cy * q[1] + c0
        if abs(fp) < 1e-12:
            pts.append(p)
        if fp * fq < -1e-24:
            s = fp / (fp - fq)
            pts.append((p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1])))
    ded = []
    for p in pts:
        if not any(math.hypot(p[0] - r[0], p[1] - r[1]) < 1e-12 for r in ded):
            ded.append(p)
    if len(ded) >= 2:
        ded.sort()
        return ded[0], ded[-1]
    return None

if __name__ == "__main__":
    what = sys.argv[1]
    if what == "arr":
        W = walls(1.0)
        print("% distinct walls at a=1:", len(W))
        tri = [(0, 0), (0.5, 0), (0.5, 0.5)]
        segs = []
        for w in W:
            s = clip_triangle(w, tri)
            if s and math.hypot(s[0][0] - s[1][0], s[0][1] - s[1][1]) > 1e-9:
                segs.append(s)
        print("% walls meeting the triangle in a segment:", len(segs))
        for (p, q) in segs:
            print("\\draw (%.5f,%.5f)--(%.5f,%.5f);" % (p[0], p[1], q[0], q[1]))
    elif what == "walls":
        for a in [1.0, 1.5]:
            print(a, len(walls(a)))

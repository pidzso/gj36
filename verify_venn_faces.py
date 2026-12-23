# verify_venn_faces.py: exact Venn-diagram checker for closed polygons with rational vertices.
# Establishes: Theorem D and Proposition 6.1 by the first program of Section 7 (diagrams/congruent_squares.txt,
# diagrams/integer_squares.txt: union connected, 32 faces with 32 distinct labels, vertex multiplicities);
# Theorem F and Proposition 6.3 by the first program of Section 7 (diagrams/six_squares.txt: 64 faces with
# 64 distinct labels, 54 points on two curves and 4 on three).
# Run time: under 5 s per diagram.
# Reads only the coordinates. Builds the planar arrangement of all polygon edges in exact rational arithmetic
# (handles crossings, touchings, points where 3 or more curves meet, and overlapping collinear edges),
# traces every face, labels it by the set of polygons containing it, and checks the Venn property:
#   union of boundaries connected, number of faces (outer face included) == 2^n, all 2^n labels distinct.
# A face label is computed from EVERY half-edge of the face and all must agree (self-check).
# Input file: one polygon per line, vertices "x,y" separated by spaces, coordinates as integers or p/q.
# Usage: python verify_venn_faces.py FILE       (prints a summary; exit code 0 iff Venn)
import sys
from fractions import Fraction as Fr
from collections import defaultdict


def read(fn):
    polys = []
    for line in open(fn):
        line = line.split('#')[0].strip()
        if not line:
            continue
        pts = []
        for tok in line.split():
            a, b = tok.split(',')
            pts.append((Fr(a), Fr(b)))
        polys.append(pts)
    return polys


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def area2(P):
    return sum(cross(P[i], P[(i + 1) % len(P)]) for i in range(len(P)))


def on_segment(p, a, b):
    if cross(sub(b, a), sub(p, a)) != 0:
        return False
    return min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])


def seg_points(a, b, c, d):
    """All points common to closed segments ab and cd that are endpoints of the common part."""
    r, s = sub(b, a), sub(d, c)
    den = cross(r, s)
    out = []
    if den != 0:
        t = Fr(cross(sub(c, a), s), den)
        u = Fr(cross(sub(c, a), r), den)
        if 0 <= t <= 1 and 0 <= u <= 1:
            out.append((a[0] + t * r[0], a[1] + t * r[1]))
    else:
        if cross(r, sub(c, a)) == 0:  # collinear
            for p in (a, b):
                if on_segment(p, c, d):
                    out.append(p)
            for p in (c, d):
                if on_segment(p, a, b):
                    out.append(p)
    return out


def point_in_poly(p, P):
    """Exact: 1 inside, 0 outside, None on boundary (non-zero winding by crossing rule)."""
    n = len(P)
    inside = False
    for i in range(n):
        a, b = P[i], P[(i + 1) % n]
        if on_segment(p, a, b):
            return None
        if (a[1] > p[1]) != (b[1] > p[1]):
            x = a[0] + (p[1] - a[1]) * (b[0] - a[0]) / (b[1] - a[1])
            if x > p[0]:
                inside = not inside
    return 1 if inside else 0


def half(v):
    return 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1


def analyse(polys):
    n = len(polys)
    P = []
    for Q in polys:
        a = area2(Q)
        assert a != 0
        P.append(Q if a > 0 else Q[::-1])  # counterclockwise
    segs = []
    for ci, Q in enumerate(P):
        for k in range(len(Q)):
            segs.append((Q[k], Q[(k + 1) % len(Q)], ci))
    pts = [set([s[0], s[1]]) for s in segs]
    for i in range(len(segs)):
        for j in range(i + 1, len(segs)):
            for p in seg_points(segs[i][0], segs[i][1], segs[j][0], segs[j][1]):
                pts[i].add(p)
                pts[j].add(p)
    # undirected edges -> {curve: +1 if (u->v) is the curve's ccw direction else -1}
    edges = {}
    for i, (a, b, ci) in enumerate(segs):
        d = sub(b, a)
        L = sorted(pts[i], key=lambda p: (p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1])
        for u, v in zip(L, L[1:]):
            key = (u, v) if u < v else (v, u)
            sign = 1 if key == (u, v) else -1
            dct = edges.setdefault(key, {})
            assert ci not in dct, "polygon not simple"
            dct[ci] = sign
    verts = sorted(set(p for e in edges for p in e))
    vid = {p: k for k, p in enumerate(verts)}
    hes = []  # (org, dst, edge key)
    for key in edges:
        u, v = vid[key[0]], vid[key[1]]
        hes.append((u, v, key))
        hes.append((v, u, key))
    outg = defaultdict(list)
    for h, (u, v, k) in enumerate(hes):
        outg[u].append(h)
    import functools
    pos = {}
    for u, L in outg.items():
        o = verts[u]

        def cmp(h1, h2):
            a = sub(verts[hes[h1][1]], o)
            b = sub(verts[hes[h2][1]], o)
            ha, hb = half(a), half(b)
            if ha != hb:
                return ha - hb
            c = cross(a, b)
            return -1 if c > 0 else (1 if c < 0 else 0)
        L.sort(key=functools.cmp_to_key(cmp))
        for k, h in enumerate(L):
            pos[h] = k
    twin = {}
    for h in range(0, len(hes), 2):
        twin[h] = h + 1
        twin[h + 1] = h
    nxt = {}
    for h, (u, v, k) in enumerate(hes):
        L = outg[v]
        nxt[h] = L[(pos[twin[h]] - 1) % len(L)]
    # connectivity of the union of boundaries
    adj = defaultdict(set)
    for (u, v, k) in hes:
        adj[u].add(v)
    seen = {0}
    st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    connected = len(seen) == len(verts)
    # faces
    visited = set()
    faces = []
    for h0 in range(len(hes)):
        if h0 in visited:
            continue
        cyc = []
        h = h0
        while h not in visited:
            visited.add(h)
            cyc.append(h)
            h = nxt[h]
        a = sum(cross(verts[hes[h][0]], verts[hes[h][1]]) for h in cyc)
        labels = set()
        for h in cyc:
            u, v, key = hes[h]
            pu, pv = verts[u], verts[v]
            m = ((pu[0] + pv[0]) / 2, (pu[1] + pv[1]) / 2)
            dirsign = 1 if (pu, pv) == key else -1
            lab = 0
            for c in range(n):
                if c in edges[key]:
                    if edges[key][c] == dirsign:  # left of ccw boundary = inside
                        lab |= 1 << c
                else:
                    r = point_in_poly(m, P[c])
                    assert r is not None
                    if r:
                        lab |= 1 << c
            labels.add(lab)
        assert len(labels) == 1, "inconsistent face label"
        faces.append((a, labels.pop()))
    # vertex degrees (number of curves through each vertex)
    mult = defaultdict(int)
    curves_at = defaultdict(set)
    for key, d in edges.items():
        for p in key:
            curves_at[p].update(d.keys())
    for p, cs in curves_at.items():
        if len(cs) >= 2:
            mult[len(cs)] += 1
    nbounded = sum(1 for a, l in faces if a > 0)
    nneg = sum(1 for a, l in faces if a < 0)
    labs = [l for a, l in faces]
    outer = [l for a, l in faces if a < 0]
    venn = connected and nneg == 1 and outer == [0] and len(faces) == 2 ** n and len(set(labs)) == 2 ** n
    missing = sorted(set(range(2 ** n)) - set(labs))
    split = sorted(l for l in set(labs) if labs.count(l) > 1)
    return dict(n=n, connected=connected, faces=len(faces), bounded=nbounded, negcycles=nneg,
                distinct=len(set(labs)), missing=missing, split=split,
                vertex_multiplicities=dict(mult), venn=venn,
                min_face_area=min(a / 2 for a, l in faces if a > 0) if nbounded else None)


if __name__ == '__main__':
    r = analyse(read(sys.argv[1]))
    for k, v in r.items():
        if k == 'min_face_area' and v is not None:
            v = '%s (~%.3e)' % ('exact', float(v))
        print(k, v)
    sys.exit(0 if r['venn'] else 1)

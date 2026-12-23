"""six_squares_crossings.py: companion of six_squares_check.py (Fraction arithmetic only).

Establishes: Proposition 6.3, transversality at every common point (diagrams/six_squares.txt: at each of the
54 points on two curves and each of the 4 points on three curves, the sides through the point alternate
around it, so all crossings are transversal and lie in the relative interiors of the sides), and the exact
area of the smallest face.
Usage: python six_squares_crossings.py FILE   (exit code 0 iff every common point is a transversal crossing)
Run time: under 5 s.
"""
import importlib.util
import os
import sys
from functools import cmp_to_key
from itertools import combinations

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("six_squares_check", os.path.join(here, "six_squares_check.py"))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def structure(path):
    polys = []
    for p in m.parse(path):
        polys.append(p if m.sarea(p) > 0 else list(reversed(p)))
    segs = [(p[i], p[(i + 1) % 4], k) for k, p in enumerate(polys) for i in range(4)]
    onseg = {i: {segs[i][0], segs[i][1]} for i in range(len(segs))}
    for i, j in combinations(range(len(segs)), 2):
        if segs[i][2] != segs[j][2]:
            kind, pt = m.seg_intersect(segs[i][0], segs[i][1], segs[j][0], segs[j][1])
            assert kind != "overlap"
            if kind == "point":
                onseg[i].add(pt)
                onseg[j].add(pt)
    corners = {v for p in polys for v in p}
    # around each common point: cyclic order of the curves of the outgoing darts
    rays = {}
    for i, (a, b, k) in enumerate(segs):
        r = m.sub(b, a)
        rr = m.dot(r, r)
        pts = sorted(onseg[i], key=lambda p: m.dot(m.sub(p, a), r) / rr)
        for s in range(len(pts) - 1):
            u, v = pts[s], pts[s + 1]
            rays.setdefault(u, []).append((m.sub(v, u), k))
            rays.setdefault(v, []).append((m.sub(u, v), k))
    trip = {}
    corner_hits = 0
    for x, lst in rays.items():
        if x in corners:
            if len(lst) != 2:
                corner_hits += 1
            continue
        lst.sort(key=cmp_to_key(lambda a, b: m.angle_cmp(a[0], b[0])))
        seq = [k for _, k in lst]
        h = len(seq) // 2
        cross_ok = len(seq) == 2 * h and all(seq[i] == seq[i + h] for i in range(h)) and len(set(seq[:h])) == h
        trip.setdefault(len(set(seq)), []).append(cross_ok)
    return trip, corner_hits


if __name__ == "__main__":
    path = sys.argv[1]
    t, corner_hits = structure(path)
    summary = {k: (len(v), all(v)) for k, v in sorted(t.items())}
    print("curves through a common point: (number of such points, all transversal crossings)", summary)
    print("vertices of squares on another boundary:", corner_hits)
    r = m.analyse(m.parse(path))
    area = r["smallest_face"][2]
    print("smallest face: label", r["smallest_face"][0], "area %.10e" % r["smallest_face"][1], "exact", area)
    ok = corner_hits == 0 and all(all(v) for v in t.values())
    print("all common points are transversal crossings in the relative interiors of sides:", ok)
    sys.exit(0 if ok else 1)

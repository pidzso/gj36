#!/usr/bin/env python3
"""Independent exact check of the Venn property from the definition.

Written without reference to verify_venn_faces.py,
polygon_arrangement.py or six_squares_check.py.  It does not build a plane
graph, does not trace faces and does not use Euler's formula.

Definition checked (Definition 2.1 of the paper): for n convex polygons K_i
with boundaries C_i, every one of the 2^n sets
    Omega_S = (intersection of int K_i, i in S) cap (intersection of ext K_i, i not in S)
is non-empty and connected.

Method (vertical slabs, rational arithmetic only).
  * Events: the x-coordinates of all polygon vertices and of all common points
    of two sides of different polygons.  Sides that overlap in a segment and
    vertical sides are rejected (a rational shear is applied first if a side
    is vertical).
  * Between two consecutive events x_k < x_{k+1} no two sides meet and no side
    ends, so the sides that span the open slab are totally ordered by height.
    The complement of the curves in the slab is the disjoint union of the open
    trapezoids between consecutive sides (and the two unbounded ones).  Each
    trapezoid is connected and misses every curve, so it lies in one Omega_S;
    S is found by testing an interior point against each polygon (strictly
    inside all four half-planes = interior, strictly outside one = exterior;
    the point is checked not to lie on any boundary).
  * Two trapezoids of adjacent slabs are joined when the open intervals in
    which their closures meet the common vertical line x = x_k overlap in an
    interval of positive length.  Only finitely many points of that line lie
    on a curve (no side is vertical), so the overlap contains a point off all
    curves, and a small disc around it lies in both trapezoids' component.
    Conversely a path in the complement of the curves can be moved to cross
    the event lines at points off the curves, and such a point lies in the open
    end interval of exactly one trapezoid on each side.  Hence the classes of
    the union-find structure are exactly the connected components of the
    complement of the curves.
  * The family is a Venn diagram iff the components carry all 2^n labels and
    no label is carried by two components.

Also reported, as an independent count: the common points of the boundaries,
grouped by the number of curves through them, and the common points per pair.

Usage: region_check.py FILE [FILE ...]      exit code 0 iff every file is Venn
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations


def read(path):
    polys = []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            pts = []
            for tok in line.split():
                xs, ys = tok.split(',')
                pts.append((Fr(xs), Fr(ys)))
            polys.append(pts)
    return polys


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def orient_ccw(poly):
    area2 = sum(poly[i][0] * poly[(i + 1) % len(poly)][1] - poly[(i + 1) % len(poly)][0] * poly[i][1]
                for i in range(len(poly)))
    if area2 == 0:
        raise SystemExit('degenerate polygon')
    return poly if area2 > 0 else poly[::-1]


def strictly_convex(poly):
    m = len(poly)
    return all(cross(poly[i], poly[(i + 1) % m], poly[(i + 2) % m]) > 0 for i in range(m))


def side_of(poly, p):
    """+1 interior, -1 exterior, 0 on the boundary (poly convex, ccw)."""
    m = len(poly)
    cs = [cross(poly[i], poly[(i + 1) % m], p) for i in range(m)]
    if all(c > 0 for c in cs):
        return 1
    if any(c < 0 for c in cs):
        return -1
    return 0


def seg_common(a, b, c, d):
    """Common points of closed segments ab and cd: None, a point, or 'overlap'."""
    r = (b[0] - a[0], b[1] - a[1])
    s = (d[0] - c[0], d[1] - c[1])
    den = r[0] * s[1] - r[1] * s[0]
    qp = (c[0] - a[0], c[1] - a[1])
    if den == 0:
        if qp[0] * r[1] - qp[1] * r[0] != 0:
            return None                      # parallel, distinct lines
        rr = r[0] * r[0] + r[1] * r[1]
        t0 = (qp[0] * r[0] + qp[1] * r[1]) / rr
        t1 = t0 + (s[0] * r[0] + s[1] * r[1]) / rr
        lo, hi = max(0, min(t0, t1)), min(1, max(t0, t1))
        if lo > hi:
            return None
        if lo == hi:
            return (a[0] + lo * r[0], a[1] + lo * r[1])
        return 'overlap'
    t = (qp[0] * s[1] - qp[1] * s[0]) / den
    u = (qp[0] * r[1] - qp[1] * r[0]) / den
    if 0 <= t <= 1 and 0 <= u <= 1:
        return (a[0] + t * r[0], a[1] + t * r[1])
    return None


def check(path):
    polys = [orient_ccw(p) for p in read(path)]
    n = len(polys)
    out = {'file': path, 'n': n}
    if not all(strictly_convex(p) for p in polys):
        raise SystemExit('a polygon is not strictly convex')
    # squares? (four equal sides, a right angle at every vertex)
    sq = []
    for p in polys:
        e = [(p[(i + 1) % 4][0] - p[i][0], p[(i + 1) % 4][1] - p[i][1]) for i in range(4)]
        l2 = [v[0] * v[0] + v[1] * v[1] for v in e]
        right = all(e[i][0] * e[(i + 1) % 4][0] + e[i][1] * e[(i + 1) % 4][1] == 0 for i in range(4))
        sq.append(len(p) == 4 and len(set(l2)) == 1 and right)
    out['all squares'] = all(sq)
    # no vertical side: shear x -> x + y/q if needed (an affine bijection of the plane)
    q = 1
    def has_vertical(ps):
        return any(p[i][0] == p[(i + 1) % len(p)][0] for p in ps for i in range(len(p)))
    work = polys
    while has_vertical(work):
        q += 1
        work = [[(x + y / q, y) for (x, y) in p] for p in polys]
    out['shear'] = 'none' if work is polys else 'x + y/%d' % q
    polys = work
    sides = []                                   # (polygon, left end, right end)
    for i, p in enumerate(polys):
        for k in range(len(p)):
            a, b = p[k], p[(k + 1) % len(p)]
            if a[0] > b[0]:
                a, b = b, a
            sides.append((i, a, b))
    # common points
    pts = {}
    pair = {}
    for (i, a, b), (j, c, d) in combinations(sides, 2):
        if i == j:
            continue
        x = seg_common(a, b, c, d)
        if x is None:
            continue
        if x == 'overlap':
            raise SystemExit('two sides of different polygons overlap')
        pts.setdefault(x, set()).update((i, j))
        pair.setdefault((min(i, j), max(i, j)), set()).add(x)
    mult = {}
    for x, cs in pts.items():
        mult[len(cs)] = mult.get(len(cs), 0) + 1
    out['common points'] = len(pts)
    out['by number of curves'] = dict(sorted(mult.items()))
    out['sets of 3 or more curves'] = sorted(tuple(sorted(cs)) for cs in pts.values() if len(cs) >= 3)
    out['per pair'] = ' '.join('%d%d:%d' % (i, j, len(pair.get((i, j), ())))
                               for i, j in combinations(range(n), 2))
    verts = {v for p in polys for v in p}
    out['polygon vertex on another boundary'] = sum(
        1 for i, p in enumerate(polys) for v in p for j, r in enumerate(polys) if j != i and side_of(r, v) == 0)
    # slabs
    xs = sorted({v[0] for v in verts} | {x[0] for x in pts})
    def y_at(sd, x):
        _, a, b = sd
        return a[1] + (b[1] - a[1]) * (x - a[0]) / (b[0] - a[0])
    parent = []
    label = []
    def find(u):
        while parent[u] != u:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u
    def new(lab):
        parent.append(len(parent))
        label.append(lab)
        return len(parent) - 1
    def lab_of(p):
        s = []
        for r in polys:
            v = side_of(r, p)
            if v == 0:
                raise SystemExit('internal error: sample point on a boundary')
            s.append('1' if v > 0 else '0')
        return ''.join(s)
    INF = None
    outer = new('0' * n)            # the two unbounded half-planes left and right of all events
    prev = [(INF, INF, outer)]      # cells of the previous slab as (y_low, y_high, id) on the common line
    ncell = 0
    for k in range(len(xs) - 1):
        x0, x1 = xs[k], xs[k + 1]
        xm = (x0 + x1) / 2
        span = [sd for sd in sides if sd[1][0] <= x0 and sd[2][0] >= x1]
        span.sort(key=lambda sd: y_at(sd, xm))
        ym = [y_at(sd, xm) for sd in span]
        if any(ym[i] == ym[i + 1] for i in range(len(ym) - 1)):
            raise SystemExit('internal error: two sides meet inside a slab')
        cells = []                  # (id, lower side or None, upper side or None)
        for i in range(len(span) + 1):
            lo = span[i - 1] if i > 0 else None
            hi = span[i] if i < len(span) else None
            if lo is None and hi is None:
                yy = Fr(0)
            elif lo is None:
                yy = ym[0] - 1
            elif hi is None:
                yy = ym[-1] + 1
            else:
                yy = (ym[i - 1] + ym[i]) / 2
            cells.append((new(lab_of((xm, yy))), lo, hi))
            ncell += 1
        left = [(y_at(lo, x0) if lo else INF, y_at(hi, x0) if hi else INF, c) for c, lo, hi in cells]
        right = [(y_at(lo, x1) if lo else INF, y_at(hi, x1) if hi else INF, c) for c, lo, hi in cells]
        for (a0, a1, ca) in prev:
            for (b0, b1, cb) in left:
                lo = b0 if a0 is INF else (a0 if b0 is INF else max(a0, b0))
                hi = b1 if a1 is INF else (a1 if b1 is INF else min(a1, b1))
                if lo is INF or hi is INF or lo < hi:
                    if label[ca] != label[cb]:
                        raise SystemExit('internal error: joined cells with different labels')
                    parent[find(ca)] = find(cb)
        prev = right
    for (a0, a1, ca) in prev:       # right of the last event: one unbounded half-plane,
        if a0 is INF or a1 is INF or a0 < a1:   # which meets the line in the whole line
            if label[ca] != label[outer]:
                raise SystemExit('internal error: unbounded cell with a non-empty label')
            parent[find(ca)] = find(outer)
    comps = {}
    for u in range(len(parent)):
        comps.setdefault(find(u), label[u])
    per = {}
    for lab in comps.values():
        per[lab] = per.get(lab, 0) + 1
    missing = [format(m, '0%db' % n) for m in range(2 ** n) if format(m, '0%db' % n) not in per]
    split = {lab: c for lab, c in sorted(per.items()) if c > 1}
    out['events'] = len(xs)
    out['trapezoids'] = ncell
    out['components of the complement of the curves'] = len(comps)
    out['labels present'] = '%d of %d' % (len(per), 2 ** n)
    out['empty regions (labels missing)'] = missing
    out['disconnected regions (label: components)'] = split
    venn = (not missing) and (not split)
    out['VENN (every one of the 2^n regions non-empty and connected)'] = venn
    for key, val in out.items():
        print('%s: %s' % (key, val))
    print()
    return venn


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    res = [check(f) for f in sys.argv[1:]]
    sys.exit(0 if all(res) else 1)

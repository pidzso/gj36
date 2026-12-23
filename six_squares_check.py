"""six_squares_check.py: exact Venn checker for families of squares (Fraction arithmetic only).

Establishes: Theorem F and Proposition 6.3 by the second program of Section 7 (diagrams/six_squares.txt:
six squares, no two parallel, 58 common points, 54 on two curves and 4 on three, no vertex on another
boundary, 82 vertices, 144 edges, 64 faces with 64 distinct labels, pair counts, squared sides, smallest face).
It was written without reference to verify_venn_faces.py. It also accepts the diagrams of Theorem D.
Usage: python six_squares_check.py FILE [FILE ...]   (prints a summary; exit code 0 iff every FILE is Venn)
Run time: under 5 s per diagram.

Method: exact planar arrangement of all square sides; intersection points; split sides into edges;
rotation system by exact angular order; face tracing; label of each face from (a) every boundary dart
(midpoint-in-square tests for the other curves + side-of-own-curve), (b) an exact interior point
(edge midpoint offset to the left by less than its distance to the rest of the graph).
Venn iff the union of curves is connected, finitely many common points (no overlapping sides),
and each of the 2^n labels is carried by exactly one face.
"""
import sys
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations


def parse(path):
    sq = []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        pts = []
        for tok in line.split():
            x, y = tok.split(",")
            pts.append((F(x), F(y)))
        assert len(pts) == 4, line
        sq.append(pts)
    return sq


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def sarea(poly):
    s = F(0)
    for i in range(len(poly)):
        s += cross(poly[i], poly[(i + 1) % len(poly)])
    return s / 2


def is_square(p):
    e = [sub(p[(i + 1) % 4], p[i]) for i in range(4)]
    L = [dot(v, v) for v in e]
    ok = all(l == L[0] for l in L) and L[0] > 0 and all(dot(e[i], e[(i + 1) % 4]) == 0 for i in range(4))
    ok = ok and dot(sub(p[2], p[0]), sub(p[2], p[0])) == dot(sub(p[3], p[1]), sub(p[3], p[1]))
    return ok, L[0]


def inside_status(p, poly):
    """+1 strictly inside, 0 on boundary, -1 outside (poly convex CCW)."""
    mn = None
    for i in range(len(poly)):
        c = cross(sub(poly[(i + 1) % len(poly)], poly[i]), sub(p, poly[i]))
        if c < 0:
            return -1
        if c == 0:
            mn = 0
    return 0 if mn == 0 else 1


def seg_intersect(a, b, c, d):
    """Return ('none'|'point'|'overlap', point). Closed segments."""
    r = sub(b, a)
    s = sub(d, c)
    den = cross(r, s)
    qp = sub(c, a)
    if den == 0:
        if cross(qp, r) != 0:
            return ("none", None)
        rr = dot(r, r)
        t0 = dot(qp, r) / rr
        t1 = dot(sub(d, a), r) / rr
        lo, hi = min(t0, t1), max(t0, t1)
        lo, hi = max(lo, F(0)), min(hi, F(1))
        if lo > hi:
            return ("none", None)
        if lo == hi:
            return ("point", (a[0] + lo * r[0], a[1] + lo * r[1]))
        return ("overlap", None)
    t = cross(qp, s) / den
    u = cross(qp, r) / den
    if 0 <= t <= 1 and 0 <= u <= 1:
        return ("point", (a[0] + t * r[0], a[1] + t * r[1]))
    return ("none", None)


def angle_cmp(u, v):
    hu = 0 if (u[1] > 0 or (u[1] == 0 and u[0] > 0)) else 1
    hv = 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1
    if hu != hv:
        return hu - hv
    c = cross(u, v)
    return -1 if c > 0 else (1 if c < 0 else 0)


def analyse(squares, verbose=True):
    n = len(squares)
    res = {"n": n}
    polys = []
    sides = []
    for k, p in enumerate(squares):
        ok, l2 = is_square(p)
        if sarea(p) < 0:
            p = list(reversed(p))
        polys.append(p)
        res.setdefault("square_ok", []).append(ok)
        res.setdefault("side2", []).append(l2)
    segs = []  # (a, b, curve)
    for k, p in enumerate(polys):
        for i in range(4):
            segs.append((p[i], p[(i + 1) % 4], k))
    # parallel pairs
    par = []
    for i, j in combinations(range(n), 2):
        u = sub(polys[i][1], polys[i][0])
        v = sub(polys[j][1], polys[j][0])
        if cross(u, v) == 0 or dot(u, v) == 0:
            par.append((i, j))
    res["parallel_pairs"] = par
    # intersections
    overlap = False
    onseg = {i: set() for i in range(len(segs))}
    for i in range(len(segs)):
        onseg[i].add(segs[i][0])
        onseg[i].add(segs[i][1])
    for i, j in combinations(range(len(segs)), 2):
        if segs[i][2] == segs[j][2]:
            continue
        kind, pt = seg_intersect(segs[i][0], segs[i][1], segs[j][0], segs[j][1])
        if kind == "overlap":
            overlap = True
        elif kind == "point":
            onseg[i].add(pt)
            onseg[j].add(pt)
    res["overlap"] = overlap
    if overlap:
        res["venn"] = False
        res["reason"] = "overlapping sides (infinitely many common points)"
        return res
    # common points: points on >=2 curves
    curves_at = {}
    for i in range(len(segs)):
        for pt in onseg[i]:
            curves_at.setdefault(pt, set()).add(segs[i][2])
    common = {pt: cs for pt, cs in curves_at.items() if len(cs) >= 2}
    res["common_points"] = len(common)
    mult = {}
    for pt, cs in common.items():
        mult[len(cs)] = mult.get(len(cs), 0) + 1
    res["multiplicity"] = dict(sorted(mult.items()))
    res["triples"] = sorted(tuple(sorted(cs)) for cs in common.values() if len(cs) >= 3)
    pair = {}
    for pt, cs in common.items():
        for a, b in combinations(sorted(cs), 2):
            pair[(a, b)] = pair.get((a, b), 0) + 1
    res["pair_counts"] = pair
    verts_all = {v for p in polys for v in p}
    res["vertex_on_other_curve"] = [pt for pt in common if pt in verts_all]
    # build graph
    vid = {}
    coords = []

    def gid(pt):
        if pt not in vid:
            vid[pt] = len(coords)
            coords.append(pt)
        return vid[pt]

    edges = []  # (u, v, curve) with u->v along CCW orientation of its square
    for i, (a, b, k) in enumerate(segs):
        r = sub(b, a)
        rr = dot(r, r)
        pts = sorted(onseg[i], key=lambda p: dot(sub(p, a), r) / rr)
        for s in range(len(pts) - 1):
            edges.append((gid(pts[s]), gid(pts[s + 1]), k))
    V = len(coords)
    E = len(edges)
    res["V"], res["E"] = V, E
    # connectivity
    par_uf = list(range(V))

    def find(x):
        while par_uf[x] != x:
            par_uf[x] = par_uf[par_uf[x]]
            x = par_uf[x]
        return x

    for u, v, _ in edges:
        par_uf[find(u)] = find(v)
    comps = len({find(x) for x in range(V)})
    res["components"] = comps
    # transversality at 2-curve points: darts alternate between the curves around the vertex
    out = {x: [] for x in range(V)}  # dart index list
    darts = []  # (tail, head, edge index, forward?)
    for ei, (u, v, k) in enumerate(edges):
        darts.append((u, v, ei, True))
        darts.append((v, u, ei, False))
    for di, (t, h, ei, fw) in enumerate(darts):
        out[t].append(di)
    for x in range(V):
        out[x].sort(key=cmp_to_key(lambda a, b: angle_cmp(sub(coords[darts[a][1]], coords[x]), sub(coords[darts[b][1]], coords[x]))))
        for a, b in zip(out[x], out[x][1:]):
            if angle_cmp(sub(coords[darts[a][1]], coords[x]), sub(coords[darts[b][1]], coords[x])) == 0:
                raise RuntimeError("two darts in the same direction: overlap")
    nontrans = 0
    for pt, cs in common.items():
        x = vid[pt]
        seq = [edges[darts[d][2]][2] for d in out[x]]
        if len(cs) == 2 and len(seq) == 4 and not (seq[0] == seq[2] and seq[1] == seq[3] and seq[0] != seq[1]):
            nontrans += 1
        if len(cs) == 2 and len(seq) != 4:
            nontrans += 1
    res["non_transversal_double_points"] = nontrans
    pos = {}
    for x in range(V):
        for idx, d in enumerate(out[x]):
            pos[d] = (x, idx)
    # face tracing: next(d) = dart leaving head(d) that is next clockwise after twin(d)
    def twin(d):
        return d ^ 1

    def nxt(d):
        h = darts[d][1]
        x, idx = pos[twin(d)]
        lst = out[h]
        return lst[(idx - 1) % len(lst)]

    seen = [False] * len(darts)
    faces = []
    for d0 in range(len(darts)):
        if seen[d0]:
            continue
        orb = []
        d = d0
        while not seen[d]:
            seen[d] = True
            orb.append(d)
            d = nxt(d)
        assert d == d0
        faces.append(orb)
    res["F"] = len(faces)
    res["euler_ok"] = (V - E + len(faces) == 1 + comps)

    # labels
    def dart_label(d):
        t, h, ei, fw = darts[d]
        a, b = coords[t], coords[h]
        k = edges[ei][2]
        m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        lab = []
        for j in range(n):
            if j == k:
                lab.append(1 if fw else 0)  # left of a CCW side is interior
            else:
                st = inside_status(m, polys[j])
                if st == 0:
                    raise RuntimeError("edge midpoint on another curve")
                lab.append(1 if st > 0 else 0)
        return tuple(lab)

    def interior_point_label(d):
        t, h, ei, fw = darts[d]
        a, b = coords[t], coords[h]
        m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        r = sub(b, a)
        nrm = (-r[1], r[0])  # left normal
        # squared distance from m to every edge other than this one
        d2min = None
        for ej, (u, v, _) in enumerate(edges):
            if ej == ei:
                continue
            p, q = coords[u], coords[v]
            w = sub(q, p)
            tt = dot(sub(m, p), w) / dot(w, w)
            tt = min(max(tt, F(0)), F(1))
            c = (p[0] + tt * w[0], p[1] + tt * w[1])
            dd = dot(sub(m, c), sub(m, c))
            d2min = dd if d2min is None or dd < d2min else d2min
        assert d2min > 0
        s = F(1)
        nn = dot(nrm, nrm)
        while s * s * nn * 4 >= d2min:
            s /= 2
        p = (m[0] + s * nrm[0], m[1] + s * nrm[1])
        lab = []
        for j in range(n):
            st = inside_status(p, polys[j])
            if st == 0:
                raise RuntimeError("interior point on a curve")
            lab.append(1 if st > 0 else 0)
        return tuple(lab)

    flabels = []
    areas = []
    inconsistent = 0
    for orb in faces:
        labs = {dart_label(d) for d in orb}
        ip = interior_point_label(orb[0])
        ip2 = interior_point_label(orb[len(orb) // 2])
        labs.add(ip)
        labs.add(ip2)
        if len(labs) != 1:
            inconsistent += 1
        lab = next(iter(labs))
        poly = [coords[darts[d][0]] for d in orb]
        ar = sarea(poly)
        flabels.append(lab)
        areas.append(ar)
    # combinatorial fingerprint: label -> canonical cyclic sequence of (curve, CCW-direction) along boundary,
    # one entry per crossing-to-crossing piece (square corners merged)
    fc = {}
    for orb, lab in zip(faces, flabels):
        seq = [(edges[darts[d][2]][2], darts[d][3]) for d in orb]
        comp = [s for i, s in enumerate(seq) if s != seq[i - 1]] or seq[:1]
        rots = [tuple(comp[i:] + comp[:i]) for i in range(len(comp))]
        fc.setdefault("".join(map(str, lab)), []).append(min(rots))
    res["face_cycles"] = fc
    res["label_inconsistent_faces"] = inconsistent
    neg = [i for i, a in enumerate(areas) if a < 0]
    res["unbounded_faces"] = len(neg)
    res["unbounded_label_empty"] = all(sum(flabels[i]) == 0 for i in neg)
    cnt = {}
    for lab in flabels:
        cnt[lab] = cnt.get(lab, 0) + 1
    res["distinct_labels"] = len(cnt)
    res["labels_multi"] = {"".join(map(str, k)): v for k, v in cnt.items() if v > 1}
    res["labels_missing"] = 2 ** n - len(cnt)
    bounded = [(areas[i], "".join(map(str, flabels[i]))) for i in range(len(faces)) if areas[i] > 0]
    bounded.sort()
    res["smallest_face"] = (bounded[0][1], float(bounded[0][0]), bounded[0][0]) if bounded else None
    res["venn"] = (comps == 1 and not overlap and inconsistent == 0 and len(faces) == 2 ** n
                   and len(cnt) == 2 ** n and len(neg) == 1 and res["unbounded_label_empty"])
    return res


def report(name, res, full=False):
    keys = ["n", "square_ok", "parallel_pairs", "overlap", "common_points", "multiplicity", "triples",
            "vertex_on_other_curve", "non_transversal_double_points", "V", "E", "F", "components", "euler_ok",
            "label_inconsistent_faces", "unbounded_faces", "unbounded_label_empty", "distinct_labels",
            "labels_missing", "labels_multi", "venn", "reason"]
    print("==", name)
    for k in keys:
        if k in res:
            print("  ", k, "=", res[k])
    if "smallest_face" in res and res["smallest_face"]:
        print("   smallest_face =", res["smallest_face"][0], "%.6e" % res["smallest_face"][1])
    if full:
        print("   pair_counts =", " ".join("%d%d:%d" % (a, b, v) for (a, b), v in sorted(res["pair_counts"].items())))
        print("   side2 =", [str(x) for x in res["side2"]])


if __name__ == "__main__":
    bad = 0
    for path in sys.argv[1:]:
        result = analyse(parse(path))
        report(path, result, full=True)
        bad += not result.get("venn")
    sys.exit(1 if bad else 0)

# squares_strata.py -- exact stratification of the parameter domain of the symmetric family of five
# rectangles (rectangle [-r,r]x[-1,1], five copies rotated by 72k deg about P=(x,y)) and a Venn test on every
# stratum.
#
# Establishes: Theorem A by the first program of Section 7.  The parameter P is the centre of
# rotation in the frame of the square, so P = -2(X,Y) in terms of the centre (X,Y) of the first square of the
# paper.  With r = 1 and domain "tri" (0 <= y <= x <= 1, the image of 2 T-bar under the half-turn, which by
# Lemma 3.1 gives the same configurations up to isometry) it enumerates 343 vertices, 721 edges and 379 faces
# of the closed triangle (1443 pieces), prints how many lie on the excluded side x = 1 (X = 1/2 in the paper)
# and how many in the domain, and how many event lines meet the closed triangle in a segment, decides the
# 1384 strata (cells) of the domain and finds no Venn diagram; with --crossB every
# stratum is decided a second time from the exact coordinates of the five squares at a sample point (front B)
# and compared with the decision from the sign vector (front A).  With domain "quad" it enumerates the
# quadrant (672 vertices, 1416 edges, 745 faces).  The face and label statistics printed at the end support
# Remark 4.1.
#
# Strata = nonempty sets {P in domain : sign vector of the event forms = sigma}.  Every event form is linear in P
# (squares_strata_lib.triple_form), so the strata are the faces of a line arrangement restricted to a convex
# domain: 0-cells (vertices), 1-cells (open edges) and 2-cells (open faces).  The arrangement type, and so the
# Venn property, depends only on sigma (squares_strata_lib.frontA reads sigma and constants only).
#
# Run: python squares_strata.py r domain [out] [--crossB]
#   r: rational, e.g. 1 or 51/50;  domain: "tri" (0<=y<=x<1, for r=1) or "quad" (0<=x<r, 0<=y<1)
#   out: JSON summary, default certificates/strata_<r>_<domain>.json
# Run time: "1 tri --crossB" about 5 min, "1 quad" about 2 min.
import importlib.util, os, sys, time, json
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("squares_strata_lib", os.path.join(HERE, "squares_strata_lib.py"))
lib = importlib.util.module_from_spec(spec); spec.loader.exec_module(lib)
kq, K0, K1 = lib.kq, lib.K0, lib.K1

def domain_forms(r, dom):
    # list of (form, strict); inside means form >= 0 (or > 0 if strict)
    if dom == "tri":
        return [((K0, K0, K1), False),                 # y >= 0
                ((K0, K1, lib.kneg(K1)), False),       # x - y >= 0
                ((K1, lib.kneg(K1), K0), True)]        # 1 - x > 0
    if dom == "quad":
        return [((K0, K1, K0), False), ((K0, K0, K1), False),
                ((kq(r), lib.kneg(K1), K0), True), ((K1, K0, lib.kneg(K1)), True)]
    raise ValueError(dom)

def intersect(f, g):
    det = lib.ksub(lib.kmul(f[1], g[2]), lib.kmul(g[1], f[2]))
    if lib.kiszero(det): return None
    di = lib.kinv(det)
    x = lib.kmul(lib.ksub(lib.kmul(g[0], f[2]), lib.kmul(f[0], g[2])), di)
    y = lib.kmul(lib.ksub(lib.kmul(f[0], g[1]), lib.kmul(g[0], f[1])), di)
    return (x, y)

def pkey(P): return (lib.kkey(P[0]), lib.kkey(P[1]))

def main():
    r = Fr(sys.argv[1]); dom = sys.argv[2]
    out = sys.argv[3] if len(sys.argv) > 3 and not sys.argv[3].startswith("--") else os.path.join(HERE, "certificates", f"strata_{str(r).replace('/', '_')}_{dom}.json")
    t0 = time.time()
    L, events, tab = lib.family_events(r)
    Ds = lib.make_Dsign(tab)
    ne = len(events)
    dfs = domain_forms(r, dom)
    lines = list(events) + [f for f, _ in dfs]
    print(f"r={r} dom={dom}: {ne} event lines, {len(lib.family_lines(r))} edges; t={time.time()-t0:.1f}s", flush=True)
    # which events coincide with a domain boundary line (as sets)
    def same_line(f, g):
        # proportional?  compare cross products
        for i in range(3):
            for j in range(i + 1, 3):
                if not lib.kiszero(lib.ksub(lib.kmul(f[i], g[j]), lib.kmul(f[j], g[i]))): return False
        return True
    ev_on_bd = {}
    for e in range(ne):
        for bi, (g, _) in enumerate(dfs):
            if same_line(events[e], g): ev_on_bd[e] = bi
    def in_dom(P, strict=False):
        for f, st in dfs:
            s = lib.ksign(lib.form_eval(f, P))
            if s < 0 or (s == 0 and st and strict): return False
        return True
    # vertices
    vert = {}   # key -> (P, set of line indices)
    nl = len(lines)
    for i in range(nl):
        for j in range(i + 1, nl):
            P = intersect(lines[i], lines[j])
            if P is None or not in_dom(P): continue
            k = pkey(P)
            if k not in vert: vert[k] = (P, set())
            vert[k][1].update((i, j))
    print(f"vertices in closed domain: {len(vert)}; t={time.time()-t0:.1f}s", flush=True)
    EF = np.array([[lib.kfloat(t) for t in f] for f in events])
    nexact = [0]
    def sigma_at(P, zeros):
        # exact signs of all event forms at P (K arithmetic); 'zeros' = the forms known to vanish, checked too.
        px, py = lib.kfloat(P[0]), lib.kfloat(P[1])
        v = EF[:, 0] + EF[:, 1] * px + EF[:, 2] * py
        sg = []
        for e in range(ne):
            s = lib.ksign(lib.form_eval(events[e], P))
            if (s == 0) != (e in zeros): raise RuntimeError("zero pattern differs from the expected one")
            if s != 0 and abs(v[e]) > 1e-6 and (v[e] > 0) != (s > 0):
                raise RuntimeError("float/exact sign disagreement")      # sanity only
            if abs(v[e]) <= 1e-6: nexact[0] += 1
            sg.append(s)
        return tuple(sg)
    def face_point(M, e, sd, target):
        # a point of the open 2-cell with sign vector 'target', found by stepping off M (on line e) to side sd
        f = events[e]
        u = (lib.kmul(f[1], kq(sd)), lib.kmul(f[2], kq(sd)))      # gradient direction of form e, times sd
        dl = Fr(1, 8)
        for _ in range(200):
            Q = (lib.kadd(M[0], lib.kmul(u[0], kq(dl))), lib.kadd(M[1], lib.kmul(u[1], kq(dl))))
            if in_dom(Q, strict=True) and all(lib.ksign(lib.form_eval(events[i], Q)) == target[i] for i in range(ne)):
                return Q
            dl /= 2
        raise RuntimeError("no interior point found")
    strata = {}   # sigma -> (dim, sample description)
    # 0-cells
    for k, (P, ls) in vert.items():
        if not in_dom(P, strict=True): continue
        zs = {i for i in ls if i < ne}
        if not zs: continue
        sg = sigma_at(P, zs)
        strata.setdefault(sg, (0, P))
    n0 = len(strata)
    print(f"0-cells: {n0}; t={time.time()-t0:.1f}s", flush=True)
    # 1-cells and 2-cells
    on_line = {e: [] for e in range(ne)}
    for k, (P, ls) in vert.items():
        for i in ls:
            if i < ne: on_line[i].append(P)
    interior = (kq(Fr(1, 2)), kq(Fr(1, 4)))
    assert in_dom(interior, strict=True)
    n1 = n2 = 0
    for e in range(ne):
        pts = on_line[e]
        if len(pts) < 2: continue
        f = events[e]
        par = 1 if not lib.kiszero(f[1]) else 0   # canonical: beta=1 -> param y; else horizontal -> param x
        pts.sort(key=lambda P: lib.kfloat(P[par]))
        # exact check of the float order of neighbours
        for a, b in zip(pts, pts[1:]):
            if lib.kcmp(a[par], b[par]) >= 0: raise RuntimeError("order/duplicate on line")
        for a, b in zip(pts, pts[1:]):
            M = (lib.kmul(lib.kadd(a[0], b[0]), kq(Fr(1, 2))), lib.kmul(lib.kadd(a[1], b[1]), kq(Fr(1, 2))))
            if not in_dom(M, strict=True): continue
            sg = sigma_at(M, {e})
            if sg not in strata: strata[sg] = (1, M); n1 += 1
            sides = (1, -1)
            if e in ev_on_bd:
                sides = (lib.ksign(lib.form_eval(f, interior)),)
            for sd in sides:
                s2 = sg[:e] + (sd,) + sg[e + 1:]
                if s2 not in strata: strata[s2] = (2, face_point(M, e, sd, s2)); n2 += 1
    print(f"1-cells: {n1}, 2-cells: {n2}, forms within 1e-6 of zero in floats (decided exactly): {nexact[0]}; t={time.time()-t0:.1f}s", flush=True)
    # completeness check: Euler characteristic of the geometric cell complex of the closed domain must be 1.
    # V = all vertices in the closed domain; E = edges of event lines + edges of boundary lines (each geometric
    # segment once); F = 2-cells found (distinct sign vectors = distinct faces).
    nb = len(dfs)
    Eg = 0
    seen_lines = set()
    for i in range(nl):
        if i < ne and i in ev_on_bd: continue          # counted with its boundary line
        cnt = sum(1 for k, (P, ls) in vert.items() if i in ls)
        if cnt >= 2: Eg += cnt - 1
    chi = len(vert) - Eg + n2
    print(f"Euler check (closed domain): V={len(vert)} E={Eg} F={n2} V-E+F={chi}", flush=True)
    if chi != 1: raise RuntimeError("Euler characteristic != 1: strata enumeration incomplete")
    # pieces on the excluded (strict) sides of the domain, pieces in the domain, event lines meeting it in a segment
    on_strict = [ne + bi for bi, (f, st) in enumerate(dfs) if st]
    v_side = sum(1 for k, (P, ls) in vert.items() if any(i in ls for i in on_strict))
    e_side = sum(max(sum(1 for k, (P, ls) in vert.items() if i in ls) - 1, 0) for i in on_strict)
    nseg = sum(1 for e in range(ne) if sum(1 for k, (P, ls) in vert.items() if e in ls) >= 2)
    npieces = len(vert) + Eg + n2
    print(f"pieces of the closed domain: {npieces}; on the excluded side(s): {v_side} vertices, {e_side} edges; "
          f"in the domain: {npieces - v_side - e_side}; event lines meeting the closed domain in a segment: {nseg}", flush=True)
    # Venn test on every stratum
    stats = {0: {}, 1: {}, 2: {}}
    hits = []; best = []
    crossB = "--crossB" in sys.argv
    nB = 0; badB = 0
    for sg, (dim, P) in strata.items():
        res = lib.frontA(L, tab, sg, Ds)
        if crossB:
            # independent front end: exact coordinates of the five rectangles at the sample point
            rb = lib.frontB(lib.polys_at(r, P)); nB += 1
            if (res['V'], res['E'], res['F'], res['faces'], res['venn']) != (rb['V'], rb['E'], rb['F'], rb['faces'], rb['venn']):
                badB += 1; print("FRONT A/B MISMATCH at", dim, lib.kfloat(P[0]), lib.kfloat(P[1]), flush=True)
        key = (res['F'], res.get('npat', -1), res['venn'])
        stats[dim][key] = stats[dim].get(key, 0) + 1
        if res['venn']:
            hits.append(dict(dim=dim, x=str(P[0]), y=str(P[1]), xf=lib.kfloat(P[0]), yf=lib.kfloat(P[1]),
                             zeros=[i for i, s in enumerate(sg) if s == 0]))
        if res.get('npat', 0) == 32:
            best.append((dim, lib.kfloat(P[0]), lib.kfloat(P[1]), res['F']))
    print(f"Venn test done; t={time.time()-t0:.1f}s", flush=True)
    if crossB:
        print(f"front B cross-check: {nB} strata, {badB} mismatches", flush=True)
        if badB: raise RuntimeError("front A/B mismatch")
    for dim in (0, 1, 2):
        tot = sum(stats[dim].values())
        print(f"dim {dim}: {tot} strata")
        for (F, npat, venn), c in sorted(stats[dim].items()):
            print(f"   faces={F:3d} patterns={npat:3d} venn={venn}: {c}")
    print("VENN STRATA:", len(hits))
    for h in hits[:50]: print("  ", h['dim'], h['xf'], h['yf'], h['zeros'])
    json.dump(dict(r=str(r), dom=dom, nevents=ne, nvert=len(vert),
                   counts={d: sum(stats[d].values()) for d in stats},
                   stats={d: [[list(k), c] for k, c in stats[d].items()] for d in stats},
                   hits=hits, all32=best[:2000]), open(out, "w"), indent=0)
    print(f"total time {time.time()-t0:.1f}s; wrote {os.path.relpath(out, HERE).replace(os.sep, '/')}")

if __name__ == "__main__":
    main()

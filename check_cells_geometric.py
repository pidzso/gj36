"""check_cells_geometric: independent geometric check of the combinatorial Venn test on degenerate configurations.

Establishes: the comparison of Section 7 between the decision from the sign vector (wall_certificate) and a
separate exact program that builds the five rectangles from coordinates in Q(s): agreement at all vertices and
edge midpoints of the plane a = 1 (NSAMPLE = -1), on all cells of the line L_F, and on 250 random vertices and
250 random edges (NSAMPLE = 250, seed 3).

Reads the exact vertices (VX lines, homogeneous coordinates in Z[t], t = 2 sin 72) and 1-cells
(E1 lines, pairs of vertices; the midpoint is used) written by wall_certificate full, and recomputes
(faces, distinct masks, Venn) with the exact geometric checker exact_rectangles.py (arithmetic in Q(sin 72)).
Checks every Venn cell, every cell on the family line, and a random sample of the others.
Run: python check_cells_geometric.py certificates/cells_delta16.txt NSAMPLE seed
     (NSAMPLE = -1: all vertices and 1-cells with a = 1)
Run time: NSAMPLE = 250 about 2 min; NSAMPLE = -1 about 9 min."""
import sys, random, importlib.util, os, time
from fractions import Fraction as Fr
here = os.path.dirname(os.path.abspath(__file__)) + os.sep
spec = importlib.util.spec_from_file_location("ex", here + "exact_rectangles.py"); E = importlib.util.module_from_spec(spec); spec.loader.exec_module(E)
fn, NS, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
V, E1 = {}, []
for line in open(fn):
    if line.startswith("VX "):
        left, right = line.split("|")
        f = left.split()
        coords = [tuple(int(x) for x in c.split(",")) for c in f[2:6]]
        V[int(f[1])] = (coords, tuple(right.split()))
    elif line.startswith("E1 "):
        left, right = line.split("|")
        f = left.split()
        E1.append((int(f[1]), int(f[2]), tuple(right.split())))


def zt_to_K(q):   # sum q_i t^i, t = 2 s
    return tuple(Fr(q[i] * 2 ** i) for i in range(4))


def point(coords):
    w = E.inv(zt_to_K(coords[3]))
    return [E.mul(zt_to_K(coords[m]), w) for m in range(3)]


def check(X, Y, a):
    half = E.scal(Fr(1, 2), a)
    R = E.rectangles(E.sub(X, half), E.add(X, half), E.sub(Y, E.K(Fr(1, 2))), E.add(Y, E.K(Fr(1, 2))))
    ok, nf, nd, prof = E.venn_check(R)
    return (str(nf), str(nd), "true" if ok else "false")


rng = random.Random(seed)
famY = E.sub(E.K(Fr(1, 2)), E.scal(Fr(1, 5), E.SQRT5))
vsel = [i for i, (c, r) in V.items() if r[2] == "true"]
esel = [k for k, e in enumerate(E1) if e[2][2] == "true"]
# family line: Y = 1/2 - 1/sqrt5 and X = a/2 - c
c0 = E.scal(Fr(2, 5), E.S)
onfam = lambda p: E.is_zero(E.sub(p[1], famY)) and E.is_zero(E.sub(p[0], E.sub(E.scal(Fr(1, 2), p[2]), c0)))
P = {i: point(c) for i, (c, r) in V.items()}
vsel += [i for i in V if onfam(P[i]) and i not in vsel]
esel += [k for k, e in enumerate(E1) if onfam(P[e[0]]) and onfam(P[e[1]]) and k not in esel]
nfam = len(vsel) + len(esel)
if NS >= 0:
    vsel += rng.sample(sorted(V), NS)
    esel += rng.sample(range(len(E1)), NS)
else:   # NS < 0: every vertex and 1-cell in the plane a = 1 (squares)
    one = E.K(1)
    vsel = [i for i in V if E.is_zero(E.sub(P[i][2], one))]
    esel = [k for k, e in enumerate(E1) if E.is_zero(E.sub(P[e[0]][2], one)) and E.is_zero(E.sub(P[e[1]][2], one))]
    nfam = 0
t0 = time.time(); bad = 0; n = 0; venn_seen = 0
for i in vsel:
    X, Y, a = P[i]
    got = check(X, Y, a); n += 1; venn_seen += got[2] == "true"
    if got != V[i][1]:
        bad += 1; print("MISMATCH vertex", i, [E.to_float(z) for z in P[i]], got, V[i][1])
for k in esel:
    i, j, r = E1[k]
    X, Y, a = [E.scal(Fr(1, 2), E.add(P[i][m], P[j][m])) for m in range(3)]
    got = check(X, Y, a); n += 1; venn_seen += got[2] == "true"
    if got != r:
        bad += 1; print("MISMATCH 1-cell", i, j, got, r)
if NS >= 0:
    print("checked", n, "cells (", nfam, "Venn or on the family line, the rest random ), Venn among them", venn_seen, "mismatches", bad, "time %.0f s" % (time.time() - t0))
else:
    print("checked", n, "cells (all vertices and edges in the plane a = 1), Venn among them", venn_seen, "mismatches", bad, "time %.0f s" % (time.time() - t0))

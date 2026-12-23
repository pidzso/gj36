# Lean 4 formalization for "Venn diagrams of five and six squares" (gj36.tex)

Five independent Lean 4 files, each checked on its own against Mathlib:

- `Threshold.lean`: the constants s = sin 72 degrees, gamma and the threshold a0 (Section 1 and Proposition 5.1(c)).
- `CountingE.lean`: the interval lemma behind Lemma 6.2 and the Euler count of the proof of Theorem E, with the geometric steps as named hypotheses.
- `TheoremD.lean`: the two explicit families of Theorem D (Proposition 6.1, Table 1, Table 2) in exact rational arithmetic: squares, non-parallel, exact common points of the boundaries in the real plane, simplicity, one point for each of the 32 labels, connectedness of the union of the boundaries, and the counting step to one face for each label with the plane graph and Euler's formula as named hypotheses.
- `TheoremF.lean`: the six squares of Theorem F (Proposition 6.3, `diagrams/six_squares.txt`) in exact rational arithmetic: squares, non-parallel, exact common points of the boundaries in the real plane, 54 points on exactly two and 4 on exactly three boundaries, one point for each of the 64 labels, the arithmetic of the face count, connectedness of the union of the boundaries, the counting step to one face for each label with the plane graph and Euler's formula as named hypotheses, and the arithmetic of Remark 6.4.
- `Lemma22.lean`: the group-theoretic core of Lemma 2.2 (a transitive action on five points contains a 5-cycle).

Statement numbers are those of the compiled paper. Every file ends with `#print axioms` for its main theorems; each depends on at most `propext`, `Classical.choice` and `Quot.sound`. The files contain no `sorry`, `admit`, new axiom or `native_decide`. Finite rational computations in `TheoremD.lean` and `TheoremF.lean` use `decide +kernel`: the decision procedure is evaluated by the Lean kernel, not by compiled code.

## What is proved

### Threshold.lean (namespace `GJ36`)

`s` is `Real.sin (2 * pi / 5)`, the Lean name of gamma is the Greek letter (written gamma here); gamma is `2/5 * s`, `a0` is `sqrt ((25 - 2 sqrt 5)/20)`, `a1` is `sqrt ((25 + 2 sqrt 5)/20)`, `quartic x = 80 x^4 - 200 x^2 + 121`. The value of s^2 is derived from Mathlib's `Real.cos_pi_div_five`.

| Lean name | Paper | Meaning |
|---|---|---|
| `s_pos`, `s_sq` | Section 1, proof of Proposition 5.1 | s > 0 and s^2 = (5 + sqrt 5)/8 |
| `gamma_eq` | Section 1 | gamma = sqrt ((5 + sqrt 5)/50) |
| `a0_sq` | Section 1 | a0^2 = (25 - 2 sqrt 5)/20 |
| `a0_quartic` | Section 1, Proposition 5.1(c) | 80 a0^4 - 200 a0^2 + 121 = 0 |
| `quartic_factor`, `quartic_pos_roots` | Section 1 | the quartic is 80 (x^2 - a0^2)(x^2 - a1^2); its positive roots are exactly a0 and a1 |
| `a0_smallest_pos_root` | Section 1 | a0 is the smallest positive root of the quartic |
| `a0_gt_one` | Section 1 | a0 > 1 |
| `prop5_1c_s_form` | proof of Proposition 5.1(c) | s (7 sqrt 5 - 5)/10 = a0 |
| `prop5_1c_a0_closed_form` | Proposition 5.1(c) | gamma (1 + cos 36) + (1 - 1/sqrt 5) sin 36 = a0 (angles in degrees, written pi/5 in Lean) |
| `a0_bounds` | Section 1 | 1.0131 < a0 < 1.0132 |

### CountingE.lean (namespace `GJ36`)

`cnt a b c d` is the number of end points of [a,b] that lie in [c,d]. `g m = m^2 - m`.

| Lean name | Paper | Meaning |
|---|---|---|
| `interval_pair` | proof of Lemma 6.2 | for closed intervals with four distinct end points, the pair of end point counts is (0,0), (1,1), (2,0) or (0,2), and (2,0) forces the first interval to be shorter |
| `lemma6_2_count_le_two` | Lemma 6.2 | for axis-parallel squares [x1, x1+r] x [y1, y1+r] and [x2, x2+t] x [y2, y2+t] with distinct x-end points and distinct y-end points, k1 k2 + k3 k4 <= 2 |
| `sum_g_add_length_le` | proof of Theorem E | for component sizes m_j >= 1: sum (m_j^2 - m_j) + c <= n^2 - n + 1, n = sum m_j |
| `theoremE_faces_le` | proof of Theorem E | with V + 2 c0 vertices, 2 V + 2 c0 edges, Euler's formula for c components and V <= sum m_j (m_j - 1): F = V + 1 + c and F <= n^2 - n + 2 |
| `theoremE_14_lt_16` | proof of Theorem E | 4^2 - 4 + 2 = 14 < 16 |
| `theoremE_counting` | Theorem E (counting step) | under the hypotheses of `theoremE_faces_le` with n = 4, faces carrying one label each cannot carry all 16 labels |

Hypotheses that stand for unformalized steps: in `lemma6_2_count_le_two` the number of common boundary points is the expression k1 k2 + k3 k4 (the identification of meeting points of sides with end point counts is not formalized); in `theoremE_faces_le` and `theoremE_counting` the vertex and edge counts (`hV`, `hE`), Euler's formula for a plane graph with c components (`heuler`), the crossing bound from Lemma 6.2 (`hcross`), and the map from faces to labels with every label attained (`lab`, `hsurj`).

### TheoremD.lean (namespace `GJ36D`)

`vC i` are the vertices of the congruent square Q_i, defined from the paper's data z_i, t_i of Table 1 (vertices z_i + w_i, z_i + J w_i, z_i - w_i, z_i - J w_i); `vI i` are the integer vertices of Q'_i in the order of Table 2. All vertices are listed counterclockwise (`ccw`). In the real plane, `side v i k` is the closed segment between consecutive vertices and `bdry v i` the union of the four sides. `crossSet v i j` is the finite set of rational meeting points of crossing sides, computed exactly. `interiorR` and `exteriorR` are the half-plane descriptions of the open interior (strictly left of all four directed sides) and of the exterior (strictly right of some side).

| Lean name | Paper | Meaning |
|---|---|---|
| `prop6_1_squares` | Proposition 6.1, Section 6.1 | each Q_i has four sides of squared length 19881/20000 and four right angles |
| `prop6_1_not_parallel` | Proposition 6.1 | no two Q_i are parallel |
| `table2_squares` | Table 2, text before it | squared sides 60840, 129850, 107242, 23602, 47624, four right angles |
| `table2_not_parallel` | text before Table 2 | no two Q'_i are parallel |
| `counts_C` | Proposition 6.1 | numbers of crossings of the pairs 01, ..., 34: 4, 2, 6, 2, 2, 4, 2, 4, 2, 2 |
| `counts_I` | Table 2 | numbers of crossings of the pairs 01, ..., 34: 4, 4, 4, 2, 4, 4, 2, 2, 2, 2 |
| `crossSet_transversal` | Proposition 6.1 | every computed common point is the meeting point of two non-parallel sides at parameters strictly between 0 and 1 along both |
| `prop6_1_crossings` | Proposition 6.1 | in R^2: bd Q_i cap bd Q_j equals the computed set for all i != j; exactly 30 points lie on two boundaries; no point lies on three; no vertex lies on another boundary |
| `table2_crossings` | Theorem D, Table 2 | the same statements for the integer squares |
| `theoremD_independent` | Theorem D | for each of the 32 labels (bit i of n for square i) there is a point inside exactly the squares of the label and outside the others, for both families |
| `theoremD_union_connected` | Proposition 6.1, Table 2 | the union of the five boundaries is a connected subset of R^2, for both families (each boundary is connected, and the boundary of square 0 meets the four others) |
| `theoremD_venn_counting_C`, `theoremD_venn_counting_I` | Remark 3.8, Proposition 6.1, Theorem D | for a finite type `Face` with a label map `lab : Face -> Fin 32`: under the hypotheses below, `Face` has 32 elements and `lab` is a bijection, so every label is the label of exactly one face |

Hypotheses of `theoremD_venn_counting_C` and `theoremD_venn_counting_I` that stand for unformalized steps: `hV` and `hE` (the plane graph of the boundaries has V = 30 + 20 vertices, the points on two boundaries with degree 4 and the vertices of the squares with degree 2, so 2E = 4 * 30 + 2 * 20), `heuler` (Euler's formula V + F = E + 2 for this connected plane graph, with F the number of elements of `Face`), and `faceOf`, `hlab` (a point inside exactly the squares of a label lies in a face that has this label). The 30 points and the point of every label are taken from `prop6_1_crossings`, `table2_crossings` and `theoremD_independent`.

### TheoremF.lean (namespace `GJ36F`)

`vF i` are the vertices of P_i in the order of `diagrams/six_squares.txt` (line i + 1), with the rational coordinates of that file. All vertices are listed counterclockwise (`ccw`). `side`, `bdry`, `crossSet`, `interiorR` and `exteriorR` are as in `TheoremD.lean`. `bset vF p` is the set of indices i with p on the boundary of P_i. `curvesThrough vF x` is the set of i for which the rational point x is a computed common point of P_i and some other P_j. `triplesF` is the set {{0,1,2}, {0,2,3}, {1,2,5}, {1,3,5}}.

| Lean name | Paper | Meaning |
|---|---|---|
| `propF_squares` | Proposition 6.3 | squared sides 614773/50000, 830561/125000, 3024153/500000, 211909/50000, 1361497/100000, 2765657/500000, four right angles |
| `propF_not_parallel` | Proposition 6.3 | no two P_i are parallel |
| `counts_F` | Proposition 6.3 | numbers of computed common points of the pairs 01, 02, 03, 04, 05, 12, 13, 14, 15, 23, 24, 25, 34, 35, 45: 4, 4, 4, 4, 2, 8, 6, 4, 8, 6, 4, 2, 2, 4, 4 |
| `crossSet_transversal` | Proposition 6.3 | every computed common point is the meeting point of two non-parallel sides at parameters strictly between 0 and 1 along both |
| `propF_crossings` | Proposition 6.3 | in R^2: bd P_i cap bd P_j equals the computed set for all i != j; exactly 58 points lie on two or more boundaries; exactly 54 lie on exactly two and exactly 4 on exactly three; no point lies on four or more; the set of boundaries through a point on three is one of the four sets of `triplesF`, and each of them occurs; no vertex lies on another boundary |
| `propF_transversal` | Proposition 6.3 | at a computed common point x, any two boundaries through x cross there: two non-parallel sides, one of each, meet at x at parameters strictly between 0 and 1 along both |
| `propF_count_arith` | text after Proposition 6.3 | with n2 and n3 the numbers of points on exactly two and exactly three boundaries: n2 + n3 + 6 * 4 = 82, (4 n2 + 6 n3 + 2 (6 * 4)) / 2 = 144, and 144 - 82 + 2 = 64 |
| `theoremF_independent` | Theorem F | for each of the 64 labels (bit i of n for square i) there is a point inside exactly the squares of the label and outside the others |
| `propF_union_connected` | Proposition 6.3 | the union of the six boundaries is a connected subset of R^2 |
| `theoremF_venn_counting` | Proposition 6.3, Theorem F | for a finite type `Face` with a label map `lab : Face -> Fin 64`: under the hypotheses below, `Face` has 64 elements and `lab` is a bijection |
| `remark6_4_faces`, `remark6_4_not_venn` | Remark 6.4 | (82 + 2k) + F = (144 + 3k) + 2 gives F = 64 + k; if this is Euler's formula for a face set with labels in `Fin 64` and k > 0, the label map is not injective |
| `remark6_4_simple_count` | Remark 6.4 | if the label map of the faces is a bijection onto `Fin 64` and Euler's formula holds for V vertices of degree 4 and c of degree 2, then V = 62 |

Hypotheses of `theoremF_venn_counting` that stand for unformalized steps: `hV` and `hE` (the plane graph has the points on exactly two boundaries, on exactly three, and the 24 vertices of the squares as its vertices, of degrees 4, 6 and 2), `heuler` (Euler's formula for this connected plane graph), `faceOf` and `hlab` (a point inside exactly the squares of a label lies in a face that has this label). The numbers 54 and 4 and the point of every label are taken from `propF_crossings` and `theoremF_independent`. In `remark6_4_not_venn` and `remark6_4_simple_count` Euler's formula is the hypothesis `heuler`; that a small change of the squares opens k of the four points into triangles and changes nothing else is not formalized.

In `propF_count_arith` only the arithmetic is formalized: that the plane graph of the boundaries has the points on two and three boundaries as vertices of degree 4 and 6 and the vertices of the squares as vertices of degree 2, and Euler's formula for it, are not. `propF_transversal` gives a crossing of a side of P_i with a side of P_j for each pair; that at a point on three boundaries the three pairs use one side of each square is not stated.

### Lemma22.lean (namespace `GJ36`)

| Lean name | Paper | Meaning |
|---|---|---|
| `lemma2_2_five_cycle` | proof of Lemma 2.2 | if a group G acts transitively on a set of five elements through a homomorphism to its permutations, some element of G acts as a 5-cycle (orbit-stabilizer and Cauchy's theorem) |

## Not formalized

- Theorems A, B and C, the normal form and the affine structure of Section 3 (Lemmas 3.1 to 3.5, Proposition 3.6, Corollary 3.7), and all computations of Section 7 on the arrangement of walls.
- Proposition 5.1(a), (b) and the geometric part of (c) (which points lie on which sides of F(a)), Proposition 5.2 and the uniqueness of the diagram.
- The geometric part of Lemma 2.2 (finiteness of the symmetry group, rotations and reflections about the centroid, the reduction to the rotation by 72 degrees) and its converse direction.
- In Theorem D and Proposition 6.1: the plane graph of the boundaries, with its 50 vertices and 80 edges, and Euler's formula (entered as hypotheses, see above), so the 32 faces, one for each label, are proved only under these hypotheses, and the step from one face per label to the Venn property (Lemma 3.4) is not formalized; the equivalence of the half-plane description of interior and exterior with the topological one.
- In Theorem F and Proposition 6.3: the plane graph with its 82 vertices and 144 edges and Euler's formula (entered as hypotheses, see above), so the 64 faces, one for each label, are proved only under these hypotheses, and the step from one face per label to the Venn property (Lemma 3.4) is not formalized; the equivalence of the half-plane description of interior and exterior with the topological one; in Remark 6.4, everything except the arithmetic.
- In Theorem E: the reduction to axis-parallel squares, the perturbation step, the plane graph of the union of the boundaries and Euler's formula (entered as hypotheses, see above), and the identification of common boundary points with the count k1 k2 + k3 k4 in Lemma 6.2.
- The figures, and the remarks apart from the counting of Remark 3.8 and the arithmetic of Remark 6.4.

## Versions

- Lean 4.36.0 (`leanprover/lean4:v4.36.0`).
- Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## How to re-check

In a Lake project that depends on this Mathlib revision and has its compiled cache, put the five files in a folder `R/gj36/` of the project and run, from the project folder:

    lake env lean R/gj36/Threshold.lean
    lake env lean R/gj36/CountingE.lean
    lake env lean R/gj36/TheoremD.lean
    lake env lean R/gj36/TheoremF.lean
    lake env lean R/gj36/Lemma22.lean

Each command exits with status 0 and prints only the `#print axioms` lines. Each file takes between one and four minutes on one core, most of it loading Mathlib (`TheoremD.lean` about 60 s, `TheoremF.lean` about 120 s).

## Files

- `Threshold.lean`, `CountingE.lean`, `TheoremD.lean`, `TheoremF.lean`, `Lemma22.lean`: the Lean files.
- `README.md`: this file.

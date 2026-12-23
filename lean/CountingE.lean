/-
CountingE.lean: the combinatorial core of Lemma 6.2 and Theorem E of "Venn diagrams of five and six squares".

What is formalized:
* Lemma 6.2, interval part. For two closed intervals [a,b], [c,d] with four distinct end points,
  the pair (number of end points of [a,b] in [c,d], number of end points of [c,d] in [a,b]) is
  (0,0), (1,1), (2,0) or (0,2), and (2,0) forces b - a < d - c (`interval_pair`). For two
  axis-parallel squares A = I_A x J_A, B = I_B x J_B whose x-end points are distinct and whose
  y-end points are distinct, the paper's count k1 k2 + k3 k4 of common boundary points is at most 2
  (`lemma6_2_count_le_two`).
* Theorem E, Euler count. For boundaries split into components with m_1, ..., m_c >= 1 boundaries
  (n in all), with V crossings, V' = V + 2 c0 vertices and E = 2 V + 2 c0 edges, Euler's formula
  V' - E + F = 1 + c gives F = V + 1 + c, and V <= sum m_j (m_j - 1) gives F <= n^2 - n + 2
  (`theoremE_faces_le`); for n = 4 this is 14 < 16 (`theoremE_14_lt_16`), and 16 labels cannot be
  carried by at most 14 faces with one label each (`theoremE_counting`).

Geometric facts that enter as hypotheses (not formalized):
* That a horizontal side I_A x {y} of A meets a vertical side {x} x J_B of B iff x in I_A and y in
  J_B, so that the number of common boundary points is k1 k2 + k3 k4 (proof of Lemma 6.2); here
  the count is the arithmetic expression in the end point counts.
* The perturbation step of the proof of Theorem E (making the 16 end points generic while keeping
  the 16 witness points), the plane-graph structure of the union of the boundaries, the vertex and
  edge counts (named hypotheses `hV`, `hE`), Euler's formula for a plane graph with c components
  (named hypothesis `heuler`), and the bound V <= sum m_j (m_j - 1) that follows from Lemma 6.2
  (named hypothesis `hcross`).
* That each face carries one label and that the 16 witness points lie in faces (the surjective map
  `lab` from faces to labels in `theoremE_counting`).
-/
import Mathlib

set_option Elab.async false

namespace GJ36

/-- Number of end points of `[a,b]` that lie in `[c,d]`. -/
noncomputable def cnt (a b c d : ℝ) : ℕ :=
  (if c ≤ a then (if a ≤ d then 1 else 0) else 0) + (if c ≤ b then (if b ≤ d then 1 else 0) else 0)

/-- Lemma 6.2, interval step: the possible pairs of end point counts of two closed intervals with
four distinct end points. -/
theorem interval_pair (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (cnt a b c d = 0 ∧ cnt c d a b = 0) ∨ (cnt a b c d = 1 ∧ cnt c d a b = 1) ∨
    (cnt a b c d = 2 ∧ cnt c d a b = 0 ∧ b - a < d - c) ∨
    (cnt a b c d = 0 ∧ cnt c d a b = 2 ∧ d - c < b - a) := by
  unfold cnt
  rcases lt_or_gt_of_ne hac with h1 | h1 <;> rcases lt_or_gt_of_ne had with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3 <;> rcases lt_or_gt_of_ne hbd with h4 | h4 <;>
    split_ifs <;>
    first
      | (exfalso; linarith)
      | (norm_num; done)
      | (norm_num; linarith)

/-- Lemma 6.2: for axis-parallel squares `A = [x1, x1+r] x [y1, y1+r]` and
`B = [x2, x2+t] x [y2, y2+t]` whose four x-end points are distinct and whose four y-end points are
distinct, the count `k1 k2 + k3 k4` of the proof is at most 2. Here `k1` counts the end points of
`J_A` in `J_B`, `k2` those of `I_B` in `I_A`, `k3` those of `J_B` in `J_A`, `k4` those of `I_A` in
`I_B`. -/
theorem lemma6_2_count_le_two (x1 y1 r x2 y2 t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hx1 : x1 ≠ x2) (hx2 : x1 ≠ x2 + t) (hx3 : x1 + r ≠ x2) (hx4 : x1 + r ≠ x2 + t)
    (hy1 : y1 ≠ y2) (hy2 : y1 ≠ y2 + t) (hy3 : y1 + r ≠ y2) (hy4 : y1 + r ≠ y2 + t) :
    cnt y1 (y1 + r) y2 (y2 + t) * cnt x2 (x2 + t) x1 (x1 + r) +
      cnt y2 (y2 + t) y1 (y1 + r) * cnt x1 (x1 + r) x2 (x2 + t) ≤ 2 := by
  have hJ := interval_pair y1 (y1 + r) y2 (y2 + t) (by linarith) (by linarith) hy1 hy2 hy3 hy4
  have hI := interval_pair x1 (x1 + r) x2 (x2 + t) (by linarith) (by linarith) hx1 hx2 hx3 hx4
  rcases hJ with ⟨e1, e3⟩ | ⟨e1, e3⟩ | ⟨e1, e3, l1⟩ | ⟨e1, e3, l1⟩ <;>
    rcases hI with ⟨e4, e2⟩ | ⟨e4, e2⟩ | ⟨e4, e2, l2⟩ | ⟨e4, e2, l2⟩ <;>
    rw [e1, e2, e3, e4] <;>
    first
      | (exfalso; linarith)
      | norm_num

/-- `g m = m^2 - m`, the maximal number of crossings of `m` boundaries that pairwise cross at most
twice. -/
def g (m : ℤ) : ℤ := m * m - m

/-- Superadditivity step of the proof of Theorem E: for component sizes `m_j >= 1`,
`sum (m_j^2 - m_j) + c <= n^2 - n + 1` with `n = sum m_j` and `c` the number of components. -/
theorem sum_g_add_length_le (ms : List ℤ) (hpos : ∀ m ∈ ms, 1 ≤ m) :
    (ms.map g).sum + ms.length ≤ g ms.sum + 1 := by
  induction ms with
  | nil => simp [g]
  | cons m t ih =>
    have hm : 1 ≤ m := hpos m (by simp)
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    cases t with
    | nil => simp [g]
    | cons m' t' =>
      have ih' := ih ht
      have hN : 1 ≤ (m' :: t').sum := by
        have hm' : 1 ≤ m' := ht m' (by simp)
        have hnn : ∀ x ∈ t', 0 ≤ x := fun x hx => by linarith [ht x (by simp [hx])]
        have : 0 ≤ t'.sum := List.sum_nonneg hnn
        simp only [List.sum_cons]; linarith
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      push_cast at ih' ⊢
      have key : g m + g (m' + t'.sum) + 1 ≤ g (m + (m' + t'.sum)) := by
        unfold g
        have : (1 : ℤ) ≤ m' + t'.sum := by simpa using hN
        nlinarith
      linarith

/-- Theorem E, Euler count. `n` boundaries form `c` components with `ms` boundaries each; `V` is
the number of crossings, `c0` the number of boundaries without crossings; after placing two extra
vertices on each boundary without crossings the plane multigraph has `V + 2 c0` vertices and
`2 V + 2 c0` edges (`hV`, `hE`); Euler's formula for a plane graph with `c` components (`heuler`)
and the crossing bound of Lemma 6.2 (`hcross`) give `F <= n^2 - n + 2`. -/
theorem theoremE_faces_le (ms : List ℤ) (hpos : ∀ m ∈ ms, 1 ≤ m)
    (n V c0 Vt E F : ℤ) (hn : n = ms.sum)
    (hV : Vt = V + 2 * c0) (hE : E = 2 * V + 2 * c0)
    (heuler : Vt - E + F = 1 + ms.length)
    (hcross : V ≤ (ms.map g).sum) :
    F = V + 1 + ms.length ∧ F ≤ n ^ 2 - n + 2 := by
  have hF : F = V + 1 + ms.length := by linarith
  refine ⟨hF, ?_⟩
  have h := sum_g_add_length_le ms hpos
  rw [hn]
  unfold g at h hcross
  have hsq : ms.sum ^ 2 = ms.sum * ms.sum := sq _
  linarith

/-- Theorem E: `4^2 - 4 + 2 = 14 < 16`. -/
theorem theoremE_14_lt_16 : (4 : ℤ) ^ 2 - 4 + 2 = 14 ∧ (14 : ℤ) < 16 := by norm_num

/-- Theorem E, conclusion of the counting. Four boundaries in the situation of
`theoremE_faces_le`, whose faces form a finite type `Face` with `F` elements, each face carrying
one label `lab f`, a subset of `{1,2,3,4}` (here `Fin 4`); if every one of the 16 labels is carried
by some face (`hsurj`, the witness points `x_W`), we get a contradiction. -/
theorem theoremE_counting (ms : List ℤ) (hpos : ∀ m ∈ ms, 1 ≤ m) (hn : ms.sum = 4)
    (V c0 Vt E : ℤ) (hV : Vt = V + 2 * c0) (hE : E = 2 * V + 2 * c0)
    (Face : Type) [Fintype Face]
    (heuler : Vt - E + (Fintype.card Face : ℤ) = 1 + ms.length)
    (hcross : V ≤ (ms.map g).sum)
    (lab : Face → Finset (Fin 4)) (hsurj : Function.Surjective lab) : False := by
  have h := (theoremE_faces_le ms hpos 4 V c0 Vt E (Fintype.card Face) hn.symm hV hE heuler
    hcross).2
  have hcard : Fintype.card (Finset (Fin 4)) ≤ Fintype.card Face :=
    Fintype.card_le_of_surjective lab hsurj
  simp [Fintype.card_finset] at hcard
  have : (16 : ℤ) ≤ Fintype.card Face := by exact_mod_cast hcard
  linarith

end GJ36

#print axioms GJ36.interval_pair
#print axioms GJ36.lemma6_2_count_le_two
#print axioms GJ36.sum_g_add_length_le
#print axioms GJ36.theoremE_faces_le
#print axioms GJ36.theoremE_14_lt_16
#print axioms GJ36.theoremE_counting

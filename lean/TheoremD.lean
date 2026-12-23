/-
TheoremD.lean: the explicit diagrams of Theorem D of "Venn diagrams of five and six squares" (Proposition 6.1
and the five integer squares of Table 2), as far as exact rational arithmetic goes.

What is formalized, for each of the two families (the five congruent squares Q_0, ..., Q_4 of
Table 1, defined from the paper's data z_i, t_i by w_i = (141/200)((1 - t_i^2)/(1 + t_i^2),
2 t_i/(1 + t_i^2)) with vertices z_i + w_i, z_i + J w_i, z_i - w_i, z_i - J w_i, J the rotation by 90
degrees; and the five squares Q'_0, ..., Q'_4 with the integer vertices of Table 2, in the order of
the table):
* each quadrilateral is a square: its four sides have the same squared length (19881/20000 for every
  congruent square; 60840, 129850, 107242, 23602, 47624 for the integer squares) and all four angles
  are right angles; no two of the five squares are parallel (Proposition 6.1 and the text after it);
* the boundaries, as subsets of the real plane R^2 (unions of the four closed sides), meet exactly
  in the finite sets computed by exact intersection of the sides: for every pair i != j,
  bd Q_i cap bd Q_j is the image of an explicit finite set of rational points, every such point is
  the meeting point of two non-parallel sides at parameters strictly between 0 and 1 along both
  (a transversal crossing in the relative interiors of the two sides); the numbers of common points
  of the pairs 01, 02, 03, 04, 12, 13, 14, 23, 24, 34 are 4, 2, 6, 2, 2, 4, 2, 4, 2, 2 for the
  congruent squares (Proposition 6.1) and 4, 4, 4, 2, 4, 4, 2, 2, 2, 2 for the integer squares;
  exactly 30 points of the plane lie on two of the boundaries, no point lies on three (the diagrams
  are simple), and no vertex of a square lies on another boundary;
* for each of the 32 labels there is an explicit rational point that lies in the interior of exactly
  the squares of the label and in the exterior of the others, so each family is an independent
  family. Interior and exterior of a square with vertices listed counterclockwise are taken in their
  half-plane description: p is interior iff it lies strictly to the left of all four directed sides,
  and exterior iff it lies strictly to the right of at least one of them (the vertices of all ten
  squares are listed counterclockwise; this is checked in `ccw`);
* the union of the five boundaries is a connected subset of R^2 (`theoremD_union_connected`) and,
  with the plane graph and Euler's formula as named hypotheses, there are 32 faces, one for each
  label (`theoremD_venn_counting_C`, `theoremD_venn_counting_I`).

Not formalized: the plane graph of the boundaries and Euler's formula (named hypotheses of the
counting step), hence not the Venn property itself; the equivalence of the half-plane description
with the topological interior and exterior of the closed square.
-/
import Mathlib

set_option Elab.async false

namespace GJ36D

/-- Points of the rational plane. -/
abbrev Q2 := ℚ × ℚ

/-- The cross product `u x v = u_1 v_2 - u_2 v_1`. -/
def cr (u v : Q2) : ℚ := u.1 * v.2 - u.2 * v.1

def dot (u v : Q2) : ℚ := u.1 * v.1 + u.2 * v.2

/-- `orient a b p > 0` iff `p` is strictly to the left of the directed line from `a` to `b`. -/
def orient (a b p : Q2) : ℚ := cr (b - a) (p - a)

/-- Parameters of the meeting point of the lines `AB` and `CD`, along `AB` and along `CD`. -/
def tpar (A B C D : Q2) : ℚ := cr (C - A) (D - C) / cr (B - A) (D - C)
def upar (A B C D : Q2) : ℚ := cr (C - A) (B - A) / cr (B - A) (D - C)

/-- The meeting point of the lines `AB` and `CD`. -/
def xpt (A B C D : Q2) : Q2 := A + tpar A B C D • (B - A)

/-- The closed segments `AB` and `CD` cross transversally in their relative interiors, at `xpt`. -/
def crosses (A B C D : Q2) : Bool :=
  decide (cr (B - A) (D - C) ≠ 0) && decide (0 < tpar A B C D) && decide (tpar A B C D < 1) &&
    decide (0 < upar A B C D) && decide (upar A B C D < 1) &&
    decide (xpt A B C D = C + upar A B C D • (D - C))

/-- A certificate that the closed segments `AB` and `CD` are disjoint: `C` and `D` lie strictly on
the same side of the line `AB`, or `A` and `B` strictly on the same side of the line `CD`. -/
def sep (A B C D : Q2) : Bool :=
  decide (0 < orient A B C * orient A B D) || decide (0 < orient C D A * orient C D B)

def check (A B C D : Q2) : Bool := crosses A B C D || sep A B C D

/-! ### The squares -/

/-- Rotation by 90 degrees. -/
def J (p : Q2) : Q2 := (-p.2, p.1)

def zC : Fin 5 → Q2 :=
  ![(-149 / 200, 22 / 200), (-108 / 200, 89 / 200), (-48 / 200, 109 / 200), (-136 / 200, 49 / 200),
    (-83 / 200, -100 / 200)]

def tC : Fin 5 → ℚ := ![1417 / 50, -106 / 25, -107 / 100, 133 / 200, 13 / 25]

def wC (i : Fin 5) : Q2 :=
  (141 / 200 * ((1 - tC i ^ 2) / (1 + tC i ^ 2)), 141 / 200 * (2 * tC i / (1 + tC i ^ 2)))

/-- The vertices of the congruent square `Q_i` of Table 1, counterclockwise. -/
def vC (i : Fin 5) : Fin 4 → Q2 := ![zC i + wC i, zC i + J (wC i), zC i - wC i, zC i - J (wC i)]

/-- The vertices of the integer square `Q'_i` of Table 2, in the order of the table. -/
def vI : Fin 5 → Fin 4 → Q2 :=
  ![![(130, -50), (-32, 136), (-218, -26), (-56, -212)],
    ![(-238, 83), (-287, -274), (70, -323), (119, 34)],
    ![(-6, 212), (-307, 83), (-178, -218), (123, -89)],
    ![(-13, -157), (128, -96), (67, 45), (-74, -16)],
    ![(15, -51), (233, -61), (243, 157), (25, 167)]]

/-- Side `k` of square `i`, as a vector. -/
def edge (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (k : Fin 4) : Q2 := v i (k + 1) - v i k

def IsSquareWithSide (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (side2 : ℚ) : Prop :=
  ∀ k : Fin 4, dot (edge v i k) (edge v i k) = side2 ∧ dot (edge v i k) (edge v i (k + 1)) = 0

/-- Two squares are parallel iff a side of one is parallel or perpendicular to a side of the
other. -/
def Parallel (v : Fin 5 → Fin 4 → Q2) (i j : Fin 5) : Prop :=
  cr (edge v i 0) (edge v j 0) = 0 ∨ dot (edge v i 0) (edge v j 0) = 0

instance (v : Fin 5 → Fin 4 → Q2) (i j : Fin 5) : Decidable (Parallel v i j) := by
  unfold Parallel; infer_instance

instance (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (s : ℚ) : Decidable (IsSquareWithSide v i s) := by
  unfold IsSquareWithSide; infer_instance

/-- The rational common points of the boundaries of squares `i` and `j`, one for every pair of
sides that cross. -/
def crossSet (v : Fin 5 → Fin 4 → Q2) (i j : Fin 5) : Finset Q2 :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun kl => crosses (v i kl.1) (v i (kl.1 + 1)) (v j kl.2) (v j (kl.2 + 1)) = true)).image
    (fun kl => xpt (v i kl.1) (v i (kl.1 + 1)) (v j kl.2) (v j (kl.2 + 1)))

/-- All points on two boundaries. -/
def allCross (v : Fin 5 → Fin 4 → Q2) : Finset Q2 :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun ij => ij.1 < ij.2)).biUnion
    (fun ij => crossSet v ij.1 ij.2)

def AllChecked (v : Fin 5 → Fin 4 → Q2) : Prop :=
  ∀ i j : Fin 5, i ≠ j → ∀ k l : Fin 4, check (v i k) (v i (k + 1)) (v j l) (v j (l + 1)) = true

instance (v : Fin 5 → Fin 4 → Q2) : Decidable (AllChecked v) := by
  unfold AllChecked; infer_instance

def insideB (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (p : Q2) : Bool :=
  decide (∀ k : Fin 4, 0 < orient (v i k) (v i (k + 1)) p)

def outsideB (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (p : Q2) : Bool :=
  decide (∃ k : Fin 4, orient (v i k) (v i (k + 1)) p < 0)

/-! ### Witness points for the 32 labels

Entry `n` of each list lies in the interior of `Q_i` iff bit `i` of `n` is 1 (bit 0 the least
significant), and in the exterior of `Q_i` otherwise. -/

def witC : List Q2 :=
  [((-2), (-2)),
   ((-12607/9728), (1009/6775)),
   ((-7684/9925), (743/813)),
   ((-4407/5795), (5231/6933)),
   ((859/4226), (189/367)),
   ((-529/8258), (748/9973)),
   ((-1009/8110), (6469/9913)),
   ((-2773/3992), (7691/9710)),
   ((-10562/8663), (3256/6911)),
   ((-7677/7532), (-55/4446)),
   ((-7865/8141), (42/67)),
   ((-5360/5847), (2403/9356)),
   ((-965/8964), (1300/8913)),
   ((-743/7028), (237/2711)),
   ((-1075/2274), (5913/7999)),
   ((-4905/6913), (169/293)),
   ((-536/2071), (-242/397)),
   ((-1590/2027), (-647/1445)),
   ((-1159/4800), (-935/6123)),
   ((-2176/7105), (-1318/8801)),
   ((-373/9513), (589/8900)),
   ((-265/4737), (224/3737)),
   ((-2206/7675), (-201/1292)),
   ((-2308/7975), (-873/6097)),
   ((-431/6097), (-97/9210)),
   ((-6901/8289), (-1253/6051)),
   ((-1018/5093), (-694/7687)),
   ((-3634/8083), (-514/9467)),
   ((-1823/9990), (-169/2632)),
   ((-1000/8119), (61/2183)),
   ((-1211/5400), (-971/9654)),
   ((-489/1729), (-117/2435))]

def witI : List Q2 :=
  [((-340), (-340)),
   ((111), (-56)),
   ((-286), (-274)),
   ((-84), (-179)),
   ((-306), (81)),
   ((-112), (66)),
   ((-254), (-40)),
   ((-217), (-27)),
   ((100), (-108)),
   ((109), (-56)),
   ((28), (-139)),
   ((-16), (-150)),
   ((101), (-98)),
   ((105), (-71)),
   ((50), (-120)),
   ((-73), (-18)),
   ((24), (143)),
   ((108), (-49)),
   ((70), (39)),
   ((87), (-1)),
   ((21), (76)),
   ((20), (48)),
   ((50), (42)),
   ((19), (25)),
   ((67), (42)),
   ((108), (-53)),
   ((68), (40)),
   ((85), (0)),
   ((61), (42)),
   ((107), (-55)),
   ((54), (38)),
   ((16), (-51))]

def LabelsOK (v : Fin 5 → Fin 4 → Q2) (w : List Q2) : Prop :=
  ∀ n : Fin 32, ∀ i : Fin 5,
    (if n.val.testBit i.val then insideB v i (w.getD n 0) else outsideB v i (w.getD n 0)) = true

instance (v : Fin 5 → Fin 4 → Q2) (w : List Q2) : Decidable (LabelsOK v w) := by
  unfold LabelsOK; infer_instance

/-! ### Exact computations (evaluated by the Lean kernel) -/

theorem ccw : ∀ i : Fin 5, ∀ k : Fin 4,
    0 < cr (edge vC i k) (edge vC i (k + 1)) ∧ 0 < cr (edge vI i k) (edge vI i (k + 1)) := by
  decide +kernel

/-- Proposition 6.1: every `Q_i` is a square with squared side `19881/20000`. -/
theorem prop6_1_squares : ∀ i : Fin 5, IsSquareWithSide vC i (19881 / 20000) := by
  decide +kernel

/-- Proposition 6.1: no two of the congruent squares are parallel. -/
theorem prop6_1_not_parallel : ∀ i j : Fin 5, i ≠ j → ¬ Parallel vC i j := by
  decide +kernel

/-- Table 2: the squared sides of the integer squares are `60840, 129850, 107242, 23602, 47624`. -/
theorem table2_squares :
    IsSquareWithSide vI 0 60840 ∧ IsSquareWithSide vI 1 129850 ∧ IsSquareWithSide vI 2 107242 ∧
      IsSquareWithSide vI 3 23602 ∧ IsSquareWithSide vI 4 47624 := by
  decide +kernel

/-- Theorem D, second family: no two of the integer squares are parallel. -/
theorem table2_not_parallel : ∀ i j : Fin 5, i ≠ j → ¬ Parallel vI i j := by
  decide +kernel

theorem checked_C : AllChecked vC := by decide +kernel

theorem checked_I : AllChecked vI := by decide +kernel

theorem counts_C :
    (crossSet vC 0 1).card = 4 ∧ (crossSet vC 0 2).card = 2 ∧ (crossSet vC 0 3).card = 6 ∧
    (crossSet vC 0 4).card = 2 ∧ (crossSet vC 1 2).card = 2 ∧ (crossSet vC 1 3).card = 4 ∧
    (crossSet vC 1 4).card = 2 ∧ (crossSet vC 2 3).card = 4 ∧ (crossSet vC 2 4).card = 2 ∧
    (crossSet vC 3 4).card = 2 := by
  decide +kernel

theorem counts_I :
    (crossSet vI 0 1).card = 4 ∧ (crossSet vI 0 2).card = 4 ∧ (crossSet vI 0 3).card = 4 ∧
    (crossSet vI 0 4).card = 2 ∧ (crossSet vI 1 2).card = 4 ∧ (crossSet vI 1 3).card = 4 ∧
    (crossSet vI 1 4).card = 2 ∧ (crossSet vI 2 3).card = 2 ∧ (crossSet vI 2 4).card = 2 ∧
    (crossSet vI 3 4).card = 2 := by
  decide +kernel

theorem allCross_C : (allCross vC).card = 30 := by decide +kernel

theorem allCross_I : (allCross vI).card = 30 := by decide +kernel

theorem noTriple_C : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    crossSet vC i j ∩ crossSet vC i k = ∅ := by decide +kernel

theorem noTriple_I : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    crossSet vI i j ∩ crossSet vI i k = ∅ := by decide +kernel

theorem noVertex_C : ∀ i j : Fin 5, i ≠ j → ∀ k : Fin 4, vC i k ∉ crossSet vC i j := by
  decide +kernel

theorem noVertex_I : ∀ i j : Fin 5, i ≠ j → ∀ k : Fin 4, vI i k ∉ crossSet vI i j := by
  decide +kernel

theorem labels_C : LabelsOK vC witC := by decide +kernel

theorem labels_I : LabelsOK vI witI := by decide +kernel

/-! ### From the computations to sets in the real plane -/

/-- The embedding of the rational plane in the real plane. -/
def toR (p : Q2) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem toR_injective : Function.Injective toR := by
  intro p q h
  simp only [toR, Prod.mk.injEq, Rat.cast_inj] at h
  exact Prod.ext h.1 h.2

def crR (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

def orR (a b p : ℝ × ℝ) : ℝ := crR (b - a) (p - a)

/-- The closed side `k` of square `i`, in the real plane. -/
def side (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (k : Fin 4) : Set (ℝ × ℝ) :=
  segment ℝ (toR (v i k)) (toR (v i (k + 1)))

/-- The boundary of square `i`: the union of its four closed sides. -/
def bdry (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) : Set (ℝ × ℝ) := ⋃ k : Fin 4, side v i k

/-- Interior of square `i` (vertices counterclockwise), half-plane description. -/
def interiorR (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) : Set (ℝ × ℝ) :=
  {p | ∀ k : Fin 4, 0 < orR (toR (v i k)) (toR (v i (k + 1))) p}

/-- Exterior of square `i` (vertices counterclockwise), half-plane description. -/
def exteriorR (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) : Set (ℝ × ℝ) :=
  {p | ∃ k : Fin 4, orR (toR (v i k)) (toR (v i (k + 1))) p < 0}

lemma orR_toR (a b p : Q2) : orR (toR a) (toR b) (toR p) = ((orient a b p : ℚ) : ℝ) := by
  simp only [orR, crR, orient, cr, toR, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

lemma crR_toR (a b c d : Q2) :
    crR (toR b - toR a) (toR d - toR c) = ((cr (b - a) (d - c) : ℚ) : ℝ) := by
  simp only [crR, cr, toR, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

lemma toR_affine (a b : Q2) (t : ℚ) : toR (a + t • (b - a)) = toR a + (t : ℝ) • (toR b - toR a) := by
  simp only [toR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]
  push_cast; rfl

lemma orR_affine (a b c d : ℝ × ℝ) (θ : ℝ) :
    orR a b (c + θ • (d - c)) = (1 - θ) * orR a b c + θ * orR a b d := by
  simp only [orR, crR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

lemma orR_of_mem {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) : orR a b p = 0 := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, -, rfl⟩ := h
  simp only [orR, crR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

/-- If `c` and `d` lie strictly on the same side of the line `ab`, the closed segments `ab` and
`cd` are disjoint. -/
lemma sep_sound {a b c d : ℝ × ℝ} (h : 0 < orR a b c * orR a b d) :
    segment ℝ a b ∩ segment ℝ c d = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp hq
  have h0 := orR_of_mem hp
  rw [segment_eq_image'] at hq
  obtain ⟨θ, hθ, rfl⟩ := hq
  rw [orR_affine] at h0
  have h1 := hθ.1
  have h2 := hθ.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rcases le_total θ (1 / 2) with hh | hh <;>
      nlinarith [mul_nonneg h1 hd.le, mul_nonneg (sub_nonneg.2 h2) hc.le]
  · rcases le_total θ (1 / 2) with hh | hh <;>
      nlinarith [mul_nonneg h1 (neg_nonneg.2 hd.le), mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hc.le)]

/-- Two non-parallel lines meet in at most one point. -/
lemma line_unique {a b c d p q : ℝ × ℝ} (hdet : crR (b - a) (d - c) ≠ 0)
    (hp1 : orR a b p = 0) (hp2 : orR c d p = 0) (hq1 : orR a b q = 0) (hq2 : orR c d q = 0) :
    p = q := by
  simp only [orR, crR, Prod.fst_sub, Prod.snd_sub] at hdet hp1 hp2 hq1 hq2
  have e1 : (p.1 - q.1) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    linear_combination (d.1 - c.1) * hp1 - (d.1 - c.1) * hq1 - (b.1 - a.1) * hp2 + (b.1 - a.1) * hq2
  have e2 : (p.2 - q.2) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    linear_combination (d.2 - c.2) * hp1 - (d.2 - c.2) * hq1 - (b.2 - a.2) * hp2 + (b.2 - a.2) * hq2
  rcases mul_eq_zero.mp e1 with h1 | h1
  · rcases mul_eq_zero.mp e2 with h2 | h2
    · exact Prod.ext (by linarith) (by linarith)
    · exact absurd h2 hdet
  · exact absurd h1 hdet

/-- The common points of the closed sides `AB` and `CD` in the real plane, as the certificate
`check` describes them. -/
def piece (A B C D : Q2) : Set (ℝ × ℝ) := if crosses A B C D then {toR (xpt A B C D)} else ∅

lemma crosses_sound {A B C D : Q2} (h : crosses A B C D = true) :
    segment ℝ (toR A) (toR B) ∩ segment ℝ (toR C) (toR D) = {toR (xpt A B C D)} := by
  simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hdet, ht0⟩, ht1⟩, hu0⟩, hu1⟩, hX⟩ := h
  have hmemAB : toR (xpt A B C D) ∈ segment ℝ (toR A) (toR B) := by
    rw [segment_eq_image']
    refine ⟨(tpar A B C D : ℝ), ⟨by exact_mod_cast ht0.le, by exact_mod_cast ht1.le⟩, ?_⟩
    rw [xpt, toR_affine]
  have hmemCD : toR (xpt A B C D) ∈ segment ℝ (toR C) (toR D) := by
    rw [segment_eq_image']
    refine ⟨(upar A B C D : ℝ), ⟨by exact_mod_cast hu0.le, by exact_mod_cast hu1.le⟩, ?_⟩
    rw [hX, toR_affine]
  have hdetR : crR (toR B - toR A) (toR D - toR C) ≠ 0 := by
    rw [crR_toR]; exact_mod_cast hdet
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact line_unique hdetR (orR_of_mem h1) (orR_of_mem h2) (orR_of_mem hmemAB)
      (orR_of_mem hmemCD)
  · rintro rfl
    exact ⟨hmemAB, hmemCD⟩

lemma check_sound {A B C D : Q2} (h : check A B C D = true) :
    segment ℝ (toR A) (toR B) ∩ segment ℝ (toR C) (toR D) = piece A B C D := by
  unfold piece
  by_cases hc : crosses A B C D = true
  · simp only [hc, ↓reduceIte]; exact crosses_sound hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hs : sep A B C D = true := by
      unfold check at h; simpa [hc] using h
    simp only [sep, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | hs
    · apply sep_sound
      rw [orR_toR, orR_toR]; exact_mod_cast hs
    · rw [Set.inter_comm]
      apply sep_sound
      rw [orR_toR, orR_toR]; exact_mod_cast hs

/-- For a family whose certificates all check, the boundaries of squares `i != j` meet exactly in
the image of `crossSet v i j`. -/
theorem bdry_inter (v : Fin 5 → Fin 4 → Q2) (hv : AllChecked v) (i j : Fin 5) (hij : i ≠ j) :
    bdry v i ∩ bdry v j = toR '' (crossSet v i j : Set Q2) := by
  ext p
  simp only [bdry, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, crossSet, Finset.coe_image,
    Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have hs := check_sound (hv i j hij k l)
    have hp : p ∈ piece (v i k) (v i (k + 1)) (v j l) (v j (l + 1)) := by
      rw [← hs]; exact ⟨hk, hl⟩
    unfold piece at hp
    split_ifs at hp with hc
    · exact ⟨xpt (v i k) (v i (k + 1)) (v j l) (v j (l + 1)), ⟨(k, l), hc, rfl⟩, hp.symm⟩
    · exact absurd hp (Set.notMem_empty p)
  · rintro ⟨x, ⟨⟨k, l⟩, hc, rfl⟩, rfl⟩
    have hs := crosses_sound hc
    have hm : toR (xpt (v i k) (v i (k + 1)) (v j l) (v j (l + 1))) ∈
        segment ℝ (toR (v i k)) (toR (v i (k + 1))) ∩ segment ℝ (toR (v j l)) (toR (v j (l + 1))) := by
      rw [hs]; rfl
    exact ⟨⟨k, hm.1⟩, ⟨l, hm.2⟩⟩

/-- Every point of `crossSet v i j` is the meeting point of two non-parallel closed sides, at
parameters strictly between 0 and 1 along both (a transversal crossing in the relative
interiors). -/
theorem crossSet_transversal (v : Fin 5 → Fin 4 → Q2) (i j : Fin 5) (x : Q2)
    (hx : x ∈ crossSet v i j) : ∃ k l : Fin 4,
      cr (v i (k + 1) - v i k) (v j (l + 1) - v j l) ≠ 0 ∧
      ∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
        x = v i k + t • (v i (k + 1) - v i k) ∧ x = v j l + u • (v j (l + 1) - v j l) := by
  simp only [crossSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨⟨k, l⟩, hc, rfl⟩ := hx
  simp only [crosses, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hdet, ht0⟩, ht1⟩, hu0⟩, hu1⟩, hX⟩ := hc
  exact ⟨k, l, hdet, _, _, ht0, ht1, hu0, hu1, rfl, hX⟩

/-- The set of points of the real plane on at least two boundaries is the image of `allCross`. -/
theorem twoBdry_eq (v : Fin 5 → Fin 4 → Q2) (hv : AllChecked v) :
    {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j} =
      toR '' (allCross v : Set Q2) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, allCross, Finset.coe_biUnion, Finset.coe_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop, Finset.mem_coe]
  constructor
  · rintro ⟨i, j, hij, hp⟩
    rcases lt_or_gt_of_ne hij with h | h
    · rw [bdry_inter v hv i j hij] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, ⟨(i, j), h, hx⟩, rfl⟩
    · rw [Set.inter_comm, bdry_inter v hv j i hij.symm] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, ⟨(j, i), h, hx⟩, rfl⟩
  · rintro ⟨x, ⟨⟨i, j⟩, h, hx⟩, rfl⟩
    refine ⟨i, j, ne_of_lt h, ?_⟩
    rw [bdry_inter v hv i j (ne_of_lt h)]
    exact ⟨x, hx, rfl⟩

theorem twoBdry_ncard (v : Fin 5 → Fin 4 → Q2) (hv : AllChecked v) :
    {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j}.ncard = (allCross v).card := by
  rw [twoBdry_eq v hv, Set.ncard_image_of_injective _ toR_injective, Set.ncard_coe_finset]

theorem noTriple_R (v : Fin 5 → Fin 4 → Q2) (hv : AllChecked v)
    (hno : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → crossSet v i j ∩ crossSet v i k = ∅)
    (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bdry v i ∩ bdry v j ∩ bdry v k = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hi, hj⟩ hk
  have h1 : p ∈ bdry v i ∩ bdry v j := ⟨hi, hj⟩
  have h2 : p ∈ bdry v i ∩ bdry v k := ⟨hi, hk⟩
  rw [bdry_inter v hv i j hij] at h1
  rw [bdry_inter v hv i k hik] at h2
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨y, hy, hxy⟩ := h2
  have := toR_injective hxy
  subst this
  have hmem : y ∈ crossSet v i j ∩ crossSet v i k := Finset.mem_inter.mpr ⟨hx, hy⟩
  rw [hno i j k hij hik hjk] at hmem
  simp at hmem

theorem noVertex_R (v : Fin 5 → Fin 4 → Q2) (hv : AllChecked v)
    (hno : ∀ i j : Fin 5, i ≠ j → ∀ k : Fin 4, v i k ∉ crossSet v i j)
    (i j : Fin 5) (hij : i ≠ j) (k : Fin 4) : toR (v i k) ∉ bdry v j := by
  intro hj
  have hi : toR (v i k) ∈ bdry v i := by
    simp only [bdry, Set.mem_iUnion]
    exact ⟨k, left_mem_segment ℝ _ _⟩
  have h : toR (v i k) ∈ bdry v i ∩ bdry v j := ⟨hi, hj⟩
  rw [bdry_inter v hv i j hij] at h
  obtain ⟨x, hx, hxe⟩ := h
  have := toR_injective hxe
  subst this
  exact hno i j hij k hx

theorem labels_R (v : Fin 5 → Fin 4 → Q2) (w : List Q2) (hw : LabelsOK v w) (n : Fin 32) :
    ∃ p : ℝ × ℝ, ∀ i : Fin 5,
      (n.val.testBit i.val = true → p ∈ interiorR v i) ∧
      (n.val.testBit i.val = false → p ∈ exteriorR v i) := by
  refine ⟨toR (w.getD n 0), fun i => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · have h := hw n i
    simp only [hb, ↓reduceIte] at h
    simp only [insideB, decide_eq_true_eq] at h
    intro k
    rw [orR_toR]; exact_mod_cast h k
  · have h := hw n i
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    simp only [outsideB, decide_eq_true_eq] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [orR_toR]; exact_mod_cast hk⟩

/-! ### Theorem D: the two families -/

/-- Proposition 6.1 (exact part): the boundaries of the congruent squares `Q_i` meet pairwise
exactly in the stated finite sets, with 4, 2, 6, 2, 2, 4, 2, 4, 2, 2 points for the pairs
01, 02, 03, 04, 12, 13, 14, 23, 24, 34; 30 points lie on two boundaries, none on three, no vertex
lies on another boundary. -/
theorem prop6_1_crossings :
    (∀ i j : Fin 5, i ≠ j → bdry vC i ∩ bdry vC j = toR '' (crossSet vC i j : Set Q2)) ∧
    {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry vC i ∩ bdry vC j}.ncard = 30 ∧
    (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → bdry vC i ∩ bdry vC j ∩ bdry vC k = ∅) ∧
    (∀ i j : Fin 5, i ≠ j → ∀ k : Fin 4, toR (vC i k) ∉ bdry vC j) :=
  ⟨bdry_inter vC checked_C, by rw [twoBdry_ncard vC checked_C, allCross_C],
    noTriple_R vC checked_C noTriple_C, noVertex_R vC checked_C noVertex_C⟩

/-- The integer squares of Table 2: the same statements, with 4, 4, 4, 2, 4, 4, 2, 2, 2, 2
crossings for the pairs 01, ..., 34 (`counts_I`). -/
theorem table2_crossings :
    (∀ i j : Fin 5, i ≠ j → bdry vI i ∩ bdry vI j = toR '' (crossSet vI i j : Set Q2)) ∧
    {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry vI i ∩ bdry vI j}.ncard = 30 ∧
    (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → bdry vI i ∩ bdry vI j ∩ bdry vI k = ∅) ∧
    (∀ i j : Fin 5, i ≠ j → ∀ k : Fin 4, toR (vI i k) ∉ bdry vI j) :=
  ⟨bdry_inter vI checked_I, by rw [twoBdry_ncard vI checked_I, allCross_I],
    noTriple_R vI checked_I noTriple_I, noVertex_R vI checked_I noVertex_I⟩

/-- Theorem D, independence: each of the two families is an independent family (in the half-plane
description of interior and exterior). -/
theorem theoremD_independent (n : Fin 32) :
    (∃ p : ℝ × ℝ, ∀ i : Fin 5, (n.val.testBit i.val = true → p ∈ interiorR vC i) ∧
      (n.val.testBit i.val = false → p ∈ exteriorR vC i)) ∧
    (∃ p : ℝ × ℝ, ∀ i : Fin 5, (n.val.testBit i.val = true → p ∈ interiorR vI i) ∧
      (n.val.testBit i.val = false → p ∈ exteriorR vI i)) :=
  ⟨labels_R vC witC labels_C n, labels_R vI witI labels_I n⟩

/-! ### Connectedness of the union and the count of faces

The union of the boundaries is connected, and the counting step that turns the incidences
and one point of every label into one face for each label, with the plane graph and Euler's formula as
named hypotheses. -/

theorem side_isPreconnected (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (k : Fin 4) :
    IsPreconnected (side v i k) := (convex_segment _ _).isPreconnected

theorem side_inter_succ (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) (k : Fin 4) :
    (side v i k ∩ side v i (k + 1)).Nonempty :=
  ⟨toR (v i (k + 1)), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- The boundary of a square (the union of its four closed sides) is connected. -/
theorem bdry_isConnected (v : Fin 5 → Fin 4 → Q2) (i : Fin 5) : IsConnected (bdry v i) := by
  refine ⟨⟨toR (v i 0), Set.mem_iUnion.2 ⟨0, left_mem_segment ℝ _ _⟩⟩, ?_⟩
  have hR : ∀ k : Fin 4, Relation.ReflTransGen
      (fun a b : Fin 4 => (side v i a ∩ side v i b).Nonempty) k (k + 1) :=
    fun k => Relation.ReflTransGen.single (side_inter_succ v i k)
  have h0 : ∀ k : Fin 4, Relation.ReflTransGen
      (fun a b : Fin 4 => (side v i a ∩ side v i b).Nonempty) 0 k := by
    intro k
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact hR 0
    · exact (hR 0).trans (hR 1)
    · exact ((hR 0).trans (hR 1)).trans (hR 2)
  have hk0 : ∀ k : Fin 4, Relation.ReflTransGen
      (fun a b : Fin 4 => (side v i a ∩ side v i b).Nonempty) k 0 := by
    intro k
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact ((hR 1).trans (hR 2)).trans (hR 3)
    · exact (hR 2).trans (hR 3)
    · exact hR 3
  exact IsPreconnected.iUnion_of_reflTransGen (fun k => side_isPreconnected v i k)
    (fun a b => (hk0 a).trans (h0 b))

/-- If the boundary of square 0 meets every other boundary in a computed common point, the union
of the boundaries is connected. -/
theorem union_bdry_isConnected (v : Fin 5 → Fin 4 → Q2) (hv : AllChecked v)
    (h0 : ∀ i : Fin 5, i ≠ 0 → 0 < (crossSet v 0 i).card) :
    IsConnected (⋃ i : Fin 5, bdry v i) := by
  have hne : (bdry v 0).Nonempty := (bdry_isConnected v 0).nonempty
  refine ⟨hne.mono (Set.subset_iUnion (fun i => bdry v i) 0), ?_⟩
  have hR : ∀ i : Fin 5, (bdry v 0 ∩ bdry v i).Nonempty := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [Set.inter_self]; exact hne
    · rw [bdry_inter v hv 0 i (Ne.symm hi)]
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (h0 i hi)
      exact ⟨toR x, x, Finset.mem_coe.2 hx, rfl⟩
  exact IsPreconnected.iUnion_of_reflTransGen (fun i => (bdry_isConnected v i).isPreconnected)
    (fun i j => Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by rw [Set.inter_comm]; exact hR i)) (hR j))

theorem meets0_C : ∀ i : Fin 5, i ≠ 0 → 0 < (crossSet vC 0 i).card := by decide +kernel

theorem meets0_I : ∀ i : Fin 5, i ≠ 0 → 0 < (crossSet vI 0 i).card := by decide +kernel

/-- Proposition 6.1 and Table 2: the union of the five boundaries is connected, for both
families. -/
theorem theoremD_union_connected :
    IsConnected (⋃ i : Fin 5, bdry vC i) ∧ IsConnected (⋃ i : Fin 5, bdry vI i) :=
  ⟨union_bdry_isConnected vC checked_C meets0_C, union_bdry_isConnected vI checked_I meets0_I⟩

/-- Counting step of Remark 3.8 for a family with 30 points on two boundaries and none on three.
Hypotheses that stand for unformalized steps: `Face` is the set of faces of the plane graph of the
five boundaries, with `V` vertices and `E` edges; `hV` and `hE` say that its vertices are the
points on two boundaries (degree 4) and the 20 vertices of the squares (degree 2); `heuler` is
Euler's formula for this connected plane graph; `faceOf` and `hlab` say that a point inside
exactly the squares of the label `n` lies in a face whose label is `n`. Conclusion: there are 32
faces and every label is the label of exactly one face. -/
theorem venn_counting (v : Fin 5 → Fin 4 → Q2)
    (h30 : {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j}.ncard = 30)
    (hind : ∀ n : Fin 32, ∃ p : ℝ × ℝ, ∀ i : Fin 5,
      (n.val.testBit i.val = true → p ∈ interiorR v i) ∧
      (n.val.testBit i.val = false → p ∈ exteriorR v i))
    {Face : Type} [Fintype Face] (lab : Face → Fin 32) (faceOf : ℝ × ℝ → Face) (V E : ℕ)
    (hV : V = {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j}.ncard + 5 * 4)
    (hE : 2 * E = 4 * {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry v i ∩ bdry v j}.ncard +
      2 * (5 * 4))
    (heuler : V + Fintype.card Face = E + 2)
    (hlab : ∀ (p : ℝ × ℝ) (n : Fin 32),
      (∀ i : Fin 5, (n.val.testBit i.val = true → p ∈ interiorR v i) ∧
        (n.val.testBit i.val = false → p ∈ exteriorR v i)) → lab (faceOf p) = n) :
    Fintype.card Face = 32 ∧ Function.Bijective lab := by
  rw [h30] at hV hE
  have hF : Fintype.card Face = 32 := by omega
  have hsurj : Function.Surjective lab := fun n => by
    obtain ⟨p, hp⟩ := hind n
    exact ⟨faceOf p, hlab p n hp⟩
  exact ⟨hF, (Fintype.bijective_iff_surjective_and_card lab).2
    ⟨hsurj, by rw [hF, Fintype.card_fin]⟩⟩

/-- Theorem D, counting step for the congruent squares of Table 1. -/
theorem theoremD_venn_counting_C {Face : Type} [Fintype Face] (lab : Face → Fin 32)
    (faceOf : ℝ × ℝ → Face) (V E : ℕ)
    (hV : V = {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry vC i ∩ bdry vC j}.ncard + 5 * 4)
    (hE : 2 * E = 4 * {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry vC i ∩ bdry vC j}.ncard +
      2 * (5 * 4))
    (heuler : V + Fintype.card Face = E + 2)
    (hlab : ∀ (p : ℝ × ℝ) (n : Fin 32),
      (∀ i : Fin 5, (n.val.testBit i.val = true → p ∈ interiorR vC i) ∧
        (n.val.testBit i.val = false → p ∈ exteriorR vC i)) → lab (faceOf p) = n) :
    Fintype.card Face = 32 ∧ Function.Bijective lab :=
  venn_counting vC prop6_1_crossings.2.1 (fun n => (theoremD_independent n).1) lab faceOf V E
    hV hE heuler hlab

/-- Theorem D, counting step for the integer squares of Table 2. -/
theorem theoremD_venn_counting_I {Face : Type} [Fintype Face] (lab : Face → Fin 32)
    (faceOf : ℝ × ℝ → Face) (V E : ℕ)
    (hV : V = {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry vI i ∩ bdry vI j}.ncard + 5 * 4)
    (hE : 2 * E = 4 * {p : ℝ × ℝ | ∃ i j : Fin 5, i ≠ j ∧ p ∈ bdry vI i ∩ bdry vI j}.ncard +
      2 * (5 * 4))
    (heuler : V + Fintype.card Face = E + 2)
    (hlab : ∀ (p : ℝ × ℝ) (n : Fin 32),
      (∀ i : Fin 5, (n.val.testBit i.val = true → p ∈ interiorR vI i) ∧
        (n.val.testBit i.val = false → p ∈ exteriorR vI i)) → lab (faceOf p) = n) :
    Fintype.card Face = 32 ∧ Function.Bijective lab :=
  venn_counting vI table2_crossings.2.1 (fun n => (theoremD_independent n).2) lab faceOf V E
    hV hE heuler hlab

end GJ36D

#print axioms GJ36D.ccw
#print axioms GJ36D.prop6_1_squares
#print axioms GJ36D.prop6_1_not_parallel
#print axioms GJ36D.table2_squares
#print axioms GJ36D.table2_not_parallel
#print axioms GJ36D.counts_C
#print axioms GJ36D.counts_I
#print axioms GJ36D.crossSet_transversal
#print axioms GJ36D.prop6_1_crossings
#print axioms GJ36D.table2_crossings
#print axioms GJ36D.theoremD_independent
#print axioms GJ36D.theoremD_union_connected
#print axioms GJ36D.theoremD_venn_counting_C
#print axioms GJ36D.theoremD_venn_counting_I

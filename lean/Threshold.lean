/-
Threshold.lean: the threshold constant a0 of "Venn diagrams of five and six squares".

What is formalized (Section 1, the definition of s, gamma and a0, and Proposition 5.1(c)):
* s = sin 72 degrees = sin (2 pi / 5) satisfies s > 0 and s^2 = (5 + sqrt 5)/8, proved from
  Mathlib's value cos (pi/5) = (1 + sqrt 5)/4; gamma = (2/5) s = sqrt ((5 + sqrt 5)/50).
* a0 = sqrt ((25 - 2 sqrt 5)/20) satisfies a0^2 = (25 - 2 sqrt 5)/20, 80 a0^4 - 200 a0^2 + 121 = 0,
  a0 > 1, and a0 is the smallest positive root of 80 x^4 - 200 x^2 + 121 (the only other positive
  root is sqrt ((25 + 2 sqrt 5)/20) > a0).
* The two closed forms of Proposition 5.1(c) agree with a0:
  gamma (1 + cos 36) + (1 - 1/sqrt 5) sin 36 = s (7 sqrt 5 - 5)/10 = a0 (angles in degrees).
* The numerical bounds 1.0131 < a0 < 1.0132.

Not formalized: the geometric content of Proposition 5.1 (which points lie on which sides of the
rectangles of F(a)) and everything about Venn diagrams; this file is about the constants only.
-/
import Mathlib

set_option Elab.async false

namespace GJ36

open Real

/-- `s = sin 72 degrees`. -/
noncomputable def s : ℝ := Real.sin (2 * π / 5)

/-- `gamma = (2/5) s`. -/
noncomputable def γ : ℝ := 2 / 5 * s

/-- The threshold `a0 = sqrt ((25 - 2 sqrt 5) / 20)`. -/
noncomputable def a0 : ℝ := Real.sqrt ((25 - 2 * Real.sqrt 5) / 20)

/-- The other positive root of the quartic. -/
noncomputable def a1 : ℝ := Real.sqrt ((25 + 2 * Real.sqrt 5) / 20)

/-- The quartic `80 x^4 - 200 x^2 + 121`. -/
def quartic (x : ℝ) : ℝ := 80 * x ^ 4 - 200 * x ^ 2 + 121

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt5_lt : Real.sqrt 5 < 2.2361 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma lt_sqrt5 : 2.2360 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- `cos 36 degrees`. -/
lemma cos36 : Real.cos (π / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five

lemma sin36_pos : 0 < Real.sin (π / 5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

/-- `cos 72 degrees = (sqrt 5 - 1)/4`. -/
lemma cos72 : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [h, Real.cos_two_mul, cos36]
  nlinarith [sqrt5_sq]

theorem s_pos : 0 < s := by
  unfold s
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

/-- `s^2 = (5 + sqrt 5)/8` (Section 1 and proof of Proposition 5.1). -/
theorem s_sq : s ^ 2 = (5 + Real.sqrt 5) / 8 := by
  unfold s
  have h := Real.sin_sq_add_cos_sq (2 * π / 5)
  rw [cos72] at h
  nlinarith [sqrt5_sq]

/-- `gamma = sqrt ((5 + sqrt 5)/50)` (Section 1). -/
theorem gamma_eq : γ = Real.sqrt ((5 + Real.sqrt 5) / 50) := by
  have hg : 0 ≤ γ := by unfold γ; linarith [s_pos]
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by unfold γ; linarith [s_pos])]
  unfold γ
  nlinarith [s_sq]

/-- `sin 36 degrees = s (sqrt 5 - 1)/2` (proof of Proposition 5.1(c)). -/
lemma sin36 : Real.sin (π / 5) = s * (Real.sqrt 5 - 1) / 2 := by
  have h : s = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
    unfold s
    rw [← Real.sin_two_mul]; ring_nf
  rw [h, cos36]
  have h5 := sqrt5_sq
  linear_combination (-Real.sin (π / 5) / 4) * h5

lemma a0_arg_pos : 0 < (25 - 2 * Real.sqrt 5) / 20 := by
  have := sqrt5_lt; norm_num at this ⊢; linarith

theorem a0_pos : 0 < a0 := Real.sqrt_pos.mpr a0_arg_pos

/-- `a0^2 = (25 - 2 sqrt 5)/20`. -/
theorem a0_sq : a0 ^ 2 = (25 - 2 * Real.sqrt 5) / 20 := Real.sq_sqrt a0_arg_pos.le

theorem a1_sq : a1 ^ 2 = (25 + 2 * Real.sqrt 5) / 20 := Real.sq_sqrt (by positivity)

/-- `80 a0^4 - 200 a0^2 + 121 = 0` (Section 1, Proposition 5.1(c)). -/
theorem a0_quartic : quartic a0 = 0 := by
  unfold quartic
  have h4 : a0 ^ 4 = (a0 ^ 2) ^ 2 := by ring
  rw [h4, a0_sq]
  nlinarith [sqrt5_sq]

theorem a1_quartic : quartic a1 = 0 := by
  unfold quartic
  have h4 : a1 ^ 4 = (a1 ^ 2) ^ 2 := by ring
  rw [h4, a1_sq]
  nlinarith [sqrt5_sq]

/-- The quartic factors as `80 (x^2 - a0^2) (x^2 - a1^2)`. -/
theorem quartic_factor (x : ℝ) : quartic x = 80 * (x ^ 2 - a0 ^ 2) * (x ^ 2 - a1 ^ 2) := by
  unfold quartic
  rw [a0_sq, a1_sq]
  ring_nf
  rw [sqrt5_sq]
  ring

/-- `a0 > 1` (Section 1). -/
theorem a0_gt_one : 1 < a0 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  apply Real.sqrt_lt_sqrt (by norm_num)
  have := sqrt5_lt; norm_num at this ⊢; linarith

theorem a0_lt_a1 : a0 < a1 := by
  apply Real.sqrt_lt_sqrt a0_arg_pos.le
  have := sqrt5_pos; linarith

/-- The positive roots of the quartic are exactly `a0` and `a1`. -/
theorem quartic_pos_roots (x : ℝ) (hx : 0 < x) : quartic x = 0 ↔ x = a0 ∨ x = a1 := by
  constructor
  · intro h
    rw [quartic_factor] at h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · left
        have : (x - a0) * (x + a0) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · nlinarith [a0_pos]
    · right
      have ha1 : 0 < a1 := lt_trans a0_pos a0_lt_a1
      have : (x - a1) * (x + a1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · nlinarith
  · rintro (rfl | rfl)
    · exact a0_quartic
    · exact a1_quartic

/-- `a0` is the smallest positive root of `80 x^4 - 200 x^2 + 121` (Section 1). -/
theorem a0_smallest_pos_root :
    0 < a0 ∧ quartic a0 = 0 ∧ ∀ x : ℝ, 0 < x → quartic x = 0 → a0 ≤ x := by
  refine ⟨a0_pos, a0_quartic, fun x hx h => ?_⟩
  rcases (quartic_pos_roots x hx).mp h with rfl | rfl
  · exact le_rfl
  · exact a0_lt_a1.le

/-- The closed form `s (7 sqrt 5 - 5)/10` equals `a0` (proof of Proposition 5.1(c)). -/
theorem prop5_1c_s_form : s * (7 * Real.sqrt 5 - 5) / 10 = a0 := by
  have hpos : 0 < s * (7 * Real.sqrt 5 - 5) / 10 := by
    have := lt_sqrt5; have := s_pos
    apply div_pos _ (by norm_num); apply mul_pos s_pos; norm_num at *; linarith
  unfold a0
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos hpos]
  have h1 : (s * (7 * Real.sqrt 5 - 5) / 10) * (s * (7 * Real.sqrt 5 - 5) / 10)
      = s ^ 2 * (49 * Real.sqrt 5 ^ 2 - 70 * Real.sqrt 5 + 25) / 100 := by ring
  rw [h1, s_sq, sqrt5_sq]
  ring_nf
  rw [show Real.sqrt 5 ^ 2 = 5 from sqrt5_sq]
  ring

/-- Proposition 5.1(c): `gamma (1 + cos 36) + (1 - 1/sqrt 5) sin 36 = a0`. -/
theorem prop5_1c_a0_closed_form :
    γ * (1 + Real.cos (π / 5)) + (1 - 1 / Real.sqrt 5) * Real.sin (π / 5) = a0 := by
  rw [← prop5_1c_s_form, cos36, sin36]
  unfold γ
  have h5 := sqrt5_sq
  have hne : Real.sqrt 5 ≠ 0 := sqrt5_pos.ne'
  have hinv : 1 / Real.sqrt 5 = Real.sqrt 5 / 5 := by
    rw [div_eq_div_iff hne (by norm_num)]
    nlinarith [h5]
  rw [hinv]
  linear_combination (-s / 10) * h5

/-- `1.0131 < a0 < 1.0132` (Section 1). -/
theorem a0_bounds : 1.0131 < a0 ∧ a0 < 1.0132 := by
  have hl := lt_sqrt5
  have hu := sqrt5_lt
  unfold a0
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num at hl hu ⊢; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num at hl hu ⊢; linarith

end GJ36

#print axioms GJ36.s_pos
#print axioms GJ36.s_sq
#print axioms GJ36.gamma_eq
#print axioms GJ36.a0_sq
#print axioms GJ36.a0_quartic
#print axioms GJ36.quartic_factor
#print axioms GJ36.a0_gt_one
#print axioms GJ36.quartic_pos_roots
#print axioms GJ36.a0_smallest_pos_root
#print axioms GJ36.prop5_1c_s_form
#print axioms GJ36.prop5_1c_a0_closed_form
#print axioms GJ36.a0_bounds

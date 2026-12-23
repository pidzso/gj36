/-
Lemma22.lean: the group-theoretic core of Lemma 2.2 of "Venn diagrams of five and six squares".

What is formalized: if a group G acts on a set of five elements through a homomorphism
phi : G -> Perm(alpha) and the action is transitive, then some g in G acts as a 5-cycle
(`lemma2_2_five_cycle`). As in the proof of Lemma 2.2: the image of phi is a transitive group of
permutations, so its order is divisible by 5 (orbit-stabilizer), Cauchy's theorem gives an element
of order 5 in it, and a permutation of five elements of order 5 is a 5-cycle.

Not formalized: the geometric part of Lemma 2.2 (that the symmetry group of five congruent
rectangles is finite and consists of rotations and reflections about the centroid of the vertices,
the reduction from an element acting as a 5-cycle to the rotation by 72 degrees, and the converse
direction).
-/
import Mathlib

set_option Elab.async false

namespace GJ36

/-- Lemma 2.2, group-theoretic core: a transitive action on five points contains a 5-cycle. -/
theorem lemma2_2_five_cycle {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 5) (φ : G →* Equiv.Perm α) (htr : ∀ a b : α, ∃ g : G, φ g a = b) :
    ∃ g : G, (φ g).IsCycle ∧ (φ g).support.card = 5 := by
  classical
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let H : Subgroup (Equiv.Perm α) := φ.range
  have horb : MulAction.orbit H a = Set.univ := by
    ext b
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g, hg⟩ := htr a b
    exact ⟨⟨φ g, g, rfl⟩, hg⟩
  have : Fintype H := Fintype.ofFinite H
  have h5 : 5 ∣ Fintype.card H := by
    have hi := MulAction.index_stabilizer H a
    rw [horb, Set.ncard_univ, Nat.card_eq_fintype_card, hα] at hi
    rw [← Nat.card_eq_fintype_card, ← hi]
    exact Subgroup.index_dvd_card _
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 5 h5
  obtain ⟨g, hg⟩ := x.2
  refine ⟨g, ?_⟩
  have ho : orderOf (φ g) = 5 := by
    rw [hg, Subgroup.orderOf_coe, hx]
  have hsupp : (φ g).support.card ≤ 5 := by
    rw [← hα]; exact Finset.card_le_univ _
  have hc : (φ g).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order (by rw [ho]; norm_num) (by rw [ho]; omega)
  exact ⟨hc, by rw [← hc.orderOf, ho]⟩

end GJ36

#print axioms GJ36.lemma2_2_five_cycle

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Step
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Double cosets and the action on left cosets

If the subgroup and a single double coset cover the group, every
ordered pair of distinct points is a translate of the pair represented
by one and the chosen double coset representative. To test faithfulness
it suffices to have a conjugate meeting the subgroup only at one.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open MulAction

variable {G : Type} [Group G] {M : Subgroup G} {t : G}

private theorem translate (cover : ∀ x, Covered M t x) (a b : G ⧸ M) (ne : a ≠ b) :
    ∃ g : G, g • (↑(1 : G) : G ⧸ M) = a ∧ g • (↑t : G ⧸ M) = b := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨h, hh, k, hk, e⟩ :=
    DoubleCoset.eq.mp ((cover (x⁻¹ * y)).resolve_left (fun m => ne (QuotientGroup.eq.mpr m)))
  refine ⟨x * h, ?_, ?_⟩
  · change (↑(x * h * 1) : G ⧸ M) = ↑x
    rw [mul_one, QuotientGroup.mk_mul_of_mem x hh]
  change (↑(x * h * t) : G ⧸ M) = ↑y
  rw [inv_mul_eq_iff_eq_mul] at e
  rw [e, ← mul_assoc, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hk]

/-- By `MulAction.is_two_pretransitive_iff`, the coset action is doubly
transitive if the subgroup and one double coset cover the group. -/
theorem two_transitive (cover : ∀ x, Covered M t x) :
    IsMultiplyPretransitive G (G ⧸ M) 2 := by
  apply is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g, rfl, rfl⟩ := translate cover a b hab
  obtain ⟨h, rfl, rfl⟩ := translate cover c d hcd
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul], by rw [mul_smul, inv_smul_smul]⟩

/-- Trivial intersection with a conjugate implies faithfulness of the
coset action by `faithfulSMul_iff` and `MulAction.stabilizer_quotient`. -/
theorem faithful (sep : ∀ x ∈ M, t * x * t⁻¹ ∈ M → x = 1) : FaithfulSMul G (G ⧸ M) := by
  apply faithfulSMul_iff.mpr
  intro g fix
  apply sep
  · rw [← stabilizer_quotient M]
    exact mem_stabilizer_iff.mpr (fix _)
  have eq : (↑(t⁻¹) : G ⧸ M) = ↑(g * t⁻¹) := (fix _).symm
  simpa only [inv_inv, mul_assoc] using QuotientGroup.eq.mp eq

end MathlibExt.GroupTheory.PeriodicStabilizer

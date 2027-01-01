/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignPath.Coordinates
import Mathlib.GroupTheory.Sylow

/-!
# Normalizing the diagonal subgroup

The diagonal signs form a Sylow 2-subgroup. After composing with an inner automorphism,
an arbitrary automorphism sends this subgroup to itself. Its action on the lifts then
intertwines the old and new characters.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SignPath

private lemma diag_injective : Function.Injective diag := fun _ _ h ↦ congrArg G.s h

/-- The automorphism induces the permutation `σ` of the diagonal elements. -/
def Normalizes (α : MulAut G) (σ : D → D) : Prop := ∀ d, α (diag d) = diag (σ d)

/-- If an automorphism sends every `diag d` to `diag (σ d)`, then `σ` is surjective. -/
lemma Normalizes.onto {α : MulAut G} {σ : D → D} (h : Normalizes α σ) :
    Function.Surjective σ := by
  apply Finite.surjective_of_injective
  intro d e he
  apply diag_injective
  apply α.injective
  rw [h d, h e, he]

private lemma two_part : 2 ^ (Nat.card G).factorization 2 = Nat.card D := by
  rw [card_group, card_signs, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.factorization_pow_self (by decide),
    Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]

/-- Conjugate the image of the sign subgroup back to the given complement. -/
lemma normalize (α : MulAut G) : ∃ g : G, ∃ σ, Normalizes (MulAut.conj g * α) σ := by
  let f := MonoidHom.mk' diag diag_mul
  have hc : Nat.card f.range = 2 ^ (Nat.card G).factorization 2 := by
    rw [two_part]
    exact Nat.card_range_of_injective diag_injective
  have hc' : Nat.card (f.range.map α.toMonoidHom) = 2 ^ (Nat.card G).factorization 2 := by
    rw [Subgroup.card_map_of_injective (f := α.toMonoidHom) α.injective, hc]
  let P : Sylow 2 G := Sylow.ofCard _ hc
  let Q : Sylow 2 G := Sylow.ofCard _ hc'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
  have h (d : D) : ∃ e, diag e = (MulAut.conj g * α) (diag d) := by
    change (MulAut.conj g * α) (diag d) ∈ P.toSubgroup
    rw [← hg, Sylow.coe_subgroup_smul]
    apply (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr
    exact ⟨α (diag d), Subgroup.mem_map_of_mem α.toMonoidHom (show diag d ∈ f.range from
      ⟨d, rfl⟩), rfl⟩
  choose σ hσ using h
  exact ⟨g, σ, fun d ↦ (hσ d).symm⟩

/-- Every automorphism of `G` sends each lifted vector to an element with trivial signs. -/
lemma image_sign (α : MulAut G) (v : V) : (α (lift v)).s = 1 := by
  have double : v + v = -v := by
    have h : ∀ a : F, a + a = -a := by decide
    ext <;> exact h _
  have hv : lift v * lift v = (lift v)⁻¹ := by
    rw [lift_mul, cross_self, double, lift_inv]
    exact mul_one _
  have e := congrArg G.s (congrArg α hv)
  simp only [map_mul, map_inv, mul_s, inv_s] at e
  have sq (d : D) : d * d = 1 := by
    funext i
    apply Units.ext
    simpa [pow_two] using sign_sq (d i)
  rw [sq] at e
  exact inv_eq_one.mp e.symm

/-- For any automorphism of `G`, the alternating product of the `V` coordinates of
the images of two lifts vanishes exactly when the original vectors have zero alternating product. -/
lemma image_cross (α : MulAut G) (u v : V) :
    cross (α (lift u)).v (α (lift v)).v = 0 ↔ cross u v = 0 := by
  rw [← commute_iff (image_sign α u) (image_sign α v), commute_map_iff α.injective, lifts_commute]

/-- If `α` sends each `diag d` to `diag (σ d)`, then applying `α` to the lift of
`act d v` gives the conjugate of `α (lift v)` by `diag (σ d)`. -/
lemma Normalizes.action {α : MulAut G} {σ : D → D} (h : Normalizes α σ) (d : D) (v : V) :
    α (lift (act d v)) = MulAut.conj (diag (σ d)) (α (lift v)) := by
  have e : lift (act d v) = MulAut.conj (diag d) (lift v) := by
    rw [conj_diag]; simp [lift]
  rw [e, MulAut.conj_apply, map_mul, map_mul, map_inv, h, MulAut.conj_apply]

end MathlibExt.GroupTheory.SignPath

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# An HNN extension along an automorphism is a semidirect product

Let `φ` be an automorphism of a group `G`. The HNN extension of `G` along `φ`, with associated
subgroups both equal to `G` and stable letter `t` satisfying `t g t⁻¹ = φ g`, is isomorphic to
`G ⋊ ℤ`, where `1 ∈ ℤ` acts on `G` by `φ`.

The isomorphism sends `g ↦ (g, 0)` and `t ↦ (1, 1)`; its inverse sends `(g, n) ↦ g tⁿ`, which is
well defined because `φⁿ g = tⁿ g t⁻ⁿ` in the HNN extension.

## Main results

* `HNNExtension.nonempty_mulEquiv_semidirectProduct_of_mulAut`
* `HNNExtension.mulEquivSemidirectProductOfMulAut`

## References

* A. Hatcher, *Algebraic Topology*, §1.B, Example 1B.13, p. 93,
  https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf.
* C. Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg (version of
  July 29, 2022), Definition 1.3.10, p. 36,
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf.
-/

@[expose] public section

namespace HNNExtension

variable {G : Type*} [Group G]

/-- The automorphism `φ` of `G`, seen as an isomorphism between the associated subgroups `⊤` and
`⊤` of an HNN extension. -/
@[reducible] def topMulEquivOfMulAut (φ : MulAut G) : (⊤ : Subgroup G) ≃* (⊤ : Subgroup G) :=
  (Subgroup.topEquiv.trans φ).trans Subgroup.topEquiv.symm

private theorem of_zpow_apply (φ : MulAut G) (n : ℤ) (g : G) :
    (of ((φ ^ n) g) : HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ)) =
      t ^ n * of g * t ^ (-n) := by
  have h1 : ∀ x : G, (of (φ x) : HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ)) =
      t * of x * t⁻¹ := by
    intro x
    have := t_mul_of (φ := topMulEquivOfMulAut φ) ⟨x, Subgroup.mem_top x⟩
    rw [eq_mul_inv_iff_mul_eq]
    exact this.symm
  induction n using Int.induction_on generalizing g with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, h1]
    group
  | pred n ih =>
    have h2 : (φ ^ (-(n : ℤ) - 1)) g = (φ ^ (-(n : ℤ))) (φ⁻¹ g) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply]
    rw [h2, ih]
    have h3 : (of (φ⁻¹ g) : HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ)) = t⁻¹ * of g * t := by
      have := h1 (φ⁻¹ g)
      rw [MulAut.apply_inv_self] at this
      rw [this]
      group
    rw [h3]
    group

/-- The isomorphism from the HNN extension of `G` along an automorphism `φ` to `G ⋊ ℤ`, with
`n ∈ ℤ` acting by `φⁿ`: it sends `g ↦ (g, 0)` and the stable letter to `(1, 1)`. -/
noncomputable def mulEquivSemidirectProductOfMulAut (φ : MulAut G) :
    HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ) ≃*
      G ⋊[zpowersHom (MulAut G) φ] Multiplicative ℤ := by
  let S := G ⋊[zpowersHom (MulAut G) φ] Multiplicative ℤ
  let F : HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ) →* S :=
    lift SemidirectProduct.inl (SemidirectProduct.inr (Multiplicative.ofAdd 1)) fun a => by
      have := SemidirectProduct.inl_aut (φ := zpowersHom (MulAut G) φ)
        (Multiplicative.ofAdd 1) (a : G)
      simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one] at this
      rw [show ((topMulEquivOfMulAut φ a : (⊤ : Subgroup G)) : G) = φ a from rfl, this, map_inv,
        inv_mul_cancel_right]
  let Bk : S →* HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ) :=
    SemidirectProduct.lift of (zpowersHom _ t) fun n => by
      ext g
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        zpowersHom_apply]
      rw [of_zpow_apply, zpow_neg]
  refine MonoidHom.toMulEquiv F Bk ?_ ?_
  · refine HNNExtension.hom_ext (MonoidHom.ext fun g => ?_) ?_
    · change Bk (F (of g)) = of g
      have hF : F (of g) = SemidirectProduct.inl g := lift_of _ _ _ g
      rw [hF]
      exact SemidirectProduct.lift_inl _ _ _ g
    · change Bk (F t) = t
      have hF : F t = SemidirectProduct.inr (Multiplicative.ofAdd 1) := lift_t _ _ _
      rw [hF]
      exact (SemidirectProduct.lift_inr _ _ _ _).trans (by simp)
  · refine SemidirectProduct.hom_ext (MonoidHom.ext fun g => ?_)
      (MonoidHom.ext_mint ?_)
    · change F (Bk (SemidirectProduct.inl g)) = SemidirectProduct.inl g
      have hB : Bk (SemidirectProduct.inl g) = of g := SemidirectProduct.lift_inl _ _ _ g
      rw [hB]
      exact lift_of _ _ _ g
    · change F (Bk (SemidirectProduct.inr (Multiplicative.ofAdd 1))) =
        SemidirectProduct.inr (Multiplicative.ofAdd 1)
      have hB : Bk (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = t :=
        (SemidirectProduct.lift_inr _ _ _ _).trans (by simp)
      rw [hB]
      exact lift_t _ _ _

/-- **An HNN extension along an automorphism is a semidirect product.** For an automorphism `φ`
of a group `G`, the HNN extension of `G` along `φ` (stable letter `t` with `t g t⁻¹ = φ g`) is
isomorphic to the semidirect product `G ⋊ ℤ` in which `1 ∈ ℤ` acts by `φ`.

Source: A. Hatcher, *Algebraic Topology*, §1.B, Example 1B.13, p. 93, with the first edge map the
identity and the second an automorphism; the proof is derived here. -/
theorem nonempty_mulEquiv_semidirectProduct_of_mulAut (φ : MulAut G) :
    Nonempty (HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ) ≃*
      G ⋊[zpowersHom (MulAut G) φ] Multiplicative ℤ) :=
  ⟨mulEquivSemidirectProductOfMulAut φ⟩

end HNNExtension

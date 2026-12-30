/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicPole
public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeComparison

/-!
# Automorphisms preserving the infinite place

For a smooth Weierstrass curve over algebraically closed `k` with nonzero `c₄,c₆`, compare pole
orders and changes of variables to study `k`-automorphisms fixing infinity.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WeierstrassCurve WithZero

variable {k : Type} [Field k] (W : WeierstrassCurve k)

private theorem rigid_change (h₄ : W.c₄ ≠ 0) (h₆ : W.c₆ ≠ 0) (C : VariableChange k)
    (h : W = C • W) : (C.u : k) ^ 2 = 1 ∧ C.r = 0 := by
  let v : k := ↑C.u⁻¹
  have h₄' : v ^ 4 = 1 := by
    apply mul_right_cancel₀ h₄
    rw [one_mul, show v ^ 4 * W.c₄ = _ from (variableChange_c₄ W C).symm, ← h]
  have h₆' : v ^ 6 = 1 := by
    apply mul_right_cancel₀ h₆
    rw [one_mul, show v ^ 6 * W.c₆ = _ from (variableChange_c₆ W C).symm, ← h]
  have h₂ : v ^ 2 = 1 := by
    rw [show v ^ 2 = v ^ 4 * v ^ 2 by rw [h₄', one_mul], ← pow_add]
    exact h₆'
  have hu : (C.u : k) ^ 2 = 1 := by
    dsimp only [v] at h₂
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at h₂
    exact h₂
  refine ⟨hu, ?_⟩
  have hb₂ := variableChange_b₂ W C
  have hb₄ := variableChange_b₄ W C
  rw [← h, h₂, one_mul, eq_comm, add_eq_left] at hb₂
  rw [← h, h₄', one_mul] at hb₄
  rcases mul_eq_zero.mp hb₂ with ht | ht
  · have hs : (6 : k) = 0 := by
      have he : (6 : k) ^ 2 = 3 * 12 := by norm_num
      exact (sq_eq_zero_iff.mp (he.trans (by rw [ht, mul_zero])))
    have hn : W.b₂ ≠ 0 := by
      intro hz
      apply h₄
      rw [c₄, hz, show (24 : k) = 2 * 12 by norm_num, ht]; ring
    rw [hs, zero_mul, add_zero, eq_comm, add_eq_left] at hb₄
    exact (mul_eq_zero.mp hb₄).resolve_right hn
  · exact ht

private theorem equation_coord (e : W.toAffine.FunctionField ≃ₐ[k] W.toAffine.FunctionField)
    {x y : W.toAffine.CoordinateRing}
    (hx : algebraMap _ W.toAffine.FunctionField x = e (Xf W))
    (hy : algebraMap _ W.toAffine.FunctionField y = e (Yf W)) :
    (W.baseChange W.toAffine.CoordinateRing).toAffine.Equation x y := by
  rw [Affine.equation_iff']
  apply IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
  have h := image_equation W e
  rw [Affine.equation_iff'] at h
  simp only [baseChange, WeierstrassCurve.map, map_sub, map_mul, map_pow, map_add, map_zero,
    hx, hy, ← IsScalarTower.algebraMap_apply] at h ⊢
  exact h

/-- For a smooth Weierstrass curve over algebraically closed `k` with nonzero `c₄,c₆`, a
`k`-automorphism whose image of `Xf W` has a pole at infinity fixes `Xf W`. -/
theorem fixes_X [IsAlgClosed k] [W.IsElliptic] (h₄ : W.c₄ ≠ 0) (h₆ : W.c₆ ≠ 0)
    (e : W.toAffine.FunctionField ≃ₐ[k] W.toAffine.FunctionField)
    (hx : 1 < W.valuationAtInfinity (e (Xf W))) : e (Xf W) = Xf W := by
  obtain ⟨x, y, hX, hY⟩ := affine_images W e hx
  have hvx : W.valuationAtInfinity (algebraMap _ W.toAffine.FunctionField x) = exp 2 := by
    rw [hX, fixes_infinity W e hx, Xf, valuationAtInfinity_affineX]
  have hvy : W.valuationAtInfinity (algebraMap _ W.toAffine.FunctionField y) = exp 3 := by
    rw [hY, fixes_infinity W e hx, Yf, valuationAtInfinity_affineY]
  obtain ⟨r, p, rfl⟩ := (W.valuationAtInfinity_le_exp_two_iff _).mp hvx.le
  obtain ⟨t, s, q, rfl⟩ := (W.valuationAtInfinity_le_exp_three_iff _).mp hvy.le
  have hp := (W.valuationAtInfinity_add_mul_affineX_eq_exp_two_iff r p).mp hvx
  have hq := (W.valuationAtInfinity_add_mul_affineX_add_mul_affineY_eq_exp_three_iff t s q).mp hvy
  let u₁ := Units.mk0 p hp
  let u₂ := Units.mk0 q hq
  have heq := equation_coord W e hX hY
  rw [add_comm (algebraMap k _ r), add_comm _ (algebraMap k _ q * W.affineY),
    add_comm (algebraMap k _ t), ← add_assoc] at heq
  obtain ⟨_, hu, _, hC⟩ := Affine.CoordinateRing.eq_variableChange_of_equation W W u₁ u₂ r s t heq
  obtain ⟨h₂, hr⟩ := rigid_change W h₄ h₆ _ hC
  have h₁ : p = 1 := hu.symm.trans h₂
  have hr' : r = 0 := hr
  rw [← hX, h₁, hr', map_zero, map_one, one_mul, zero_add]

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

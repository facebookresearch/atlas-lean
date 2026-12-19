/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGroups

open Matrix MatrixGroups CongruenceSubgroup

#check @CongruenceSubgroup.mem_conjGL_inv_iff
#check @CongruenceSubgroup.neg_one_mem_conjGL
#check @CongruenceSubgroup.exists_Gamma0_mul_eq
#check @CongruenceSubgroup.conjGL_inv_le_Gamma0
#check @CongruenceSubgroup.le_conjGL_inv
#check @CongruenceSubgroup.adjoinNegOne_Gamma_mul_le
#check @CongruenceSubgroup.adjoinNegOne_Gamma_le_Gamma0
#check @CongruenceSubgroup.exists_mul_eq_of_mem_adjoinNegOne_Gamma_mul
#check @CongruenceSubgroup.conjGL_inv_adjoinNegOne_Gamma_le
#check @CongruenceSubgroup.le_conjGL_inv_adjoinNegOne_Gamma

-- `±Γ(6)` is normal and of finite index, and contains `-1`.
example : ((Gamma 6).adjoinNegOne).Normal := inferInstance
example : ((Gamma 6).adjoinNegOne).FiniteIndex := inferInstance
example : (-1 : SL(2, ℤ)) ∈ (Gamma 6).adjoinNegOne := (Gamma 6).neg_one_mem_adjoinNegOne

-- For any normal, resp. finite-index, subgroup: here `Γ₀(3)`, which has finite index.
example : ((Gamma0 3).adjoinNegOne).FiniteIndex := inferInstance
example (𝒢 : Subgroup SL(2, ℤ)) [𝒢.Normal] : 𝒢.adjoinNegOne.Normal := inferInstance

-- `±Γ(12) ≤ ±Γ(6) ≤ Γ₀(3)`.
example : (Gamma (2 * 6)).adjoinNegOne ≤ (Gamma 6).adjoinNegOne := adjoinNegOne_Gamma_mul_le
example : (Gamma 6).adjoinNegOne ≤ Gamma0 3 := adjoinNegOne_Gamma_le_Gamma0 (by norm_num)

namespace MathlibExtTest.HeckeAdjointGroups

-- `!![1, 1; 0, 2]` in `GL(2, ℚ)`, and its matrix.
noncomputable abbrev g₁₂ : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by simp [Matrix.det_fin_two_of])

theorem val_g₁₂ : (g₁₂ : Matrix (Fin 2) (Fin 2) ℚ) =
    (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
  rw [GeneralLinearGroup.val_mkOfDetNeZero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- For `p = 2`, `N = 3` and `A = !![1, 1; 0, 2]`, the conjugate of `Γ₀(3) ⊓ ±Γ(2)` by `A` lies in
-- `Γ₀(3)` and contains `Γ₀(3) ⊓ ±Γ(4)`.
example : conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne)
    (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ ≤ Gamma0 3 :=
  conjGL_inv_le_Gamma0 val_g₁₂ (by simp) (by simp [Matrix.det_fin_two_of]) Nat.prime_two
    (by decide)

example : Gamma0 3 ⊓ (Gamma (2 ^ 2)).adjoinNegOne ≤
    conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne) (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ :=
  le_conjGL_inv val_g₁₂ (by simp) (by simp [Matrix.det_fin_two_of]) Nat.prime_two (by decide)

-- Membership in the conjugate is the integral relation `A γ = δ A`.
example (δ : SL(2, ℤ)) :
    δ ∈ conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne)
        (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ ↔
      ∃ γ ∈ Gamma0 3 ⊓ (Gamma 2).adjoinNegOne,
        !![1, 1; 0, 2] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 1; 0, 2] :=
  mem_conjGL_inv_iff val_g₁₂

-- For `p = 2` (which divides `N = 2`), `M = 2` and `A = !![1, 1; 0, 2]`, the conjugate of `±Γ(4)`
-- by `A` lies in `±Γ(2)` and contains `±Γ(8)`.
example : conjGL (Gamma (2 * 2)).adjoinNegOne (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ ≤
    (Gamma 2).adjoinNegOne :=
  conjGL_inv_adjoinNegOne_Gamma_le val_g₁₂ two_ne_zero (by simp [Matrix.det_fin_two_of])

example : (Gamma (2 * (2 * 2))).adjoinNegOne ≤
    conjGL (Gamma (2 * 2)).adjoinNegOne (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ :=
  le_conjGL_inv_adjoinNegOne_Gamma val_g₁₂ two_ne_zero (by simp [Matrix.det_fin_two_of])

end MathlibExtTest.HeckeAdjointGroups

-- The conjugate contains `-1`.
example (g : GL (Fin 2) ℝ) : (-1 : SL(2, ℤ)) ∈ conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne) g :=
  neg_one_mem_conjGL
    (Subgroup.mem_inf.2 ⟨Gamma0_mem.2 (by simp), (Gamma 2).neg_one_mem_adjoinNegOne⟩) g

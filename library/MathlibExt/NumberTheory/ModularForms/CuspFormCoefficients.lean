/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Dual.SeparatingFamily
public import MathlibExt.NumberTheory.ModularForms.FiniteDimensionalArithmetic

/-!
# Finitely many coefficients determine a cusp form on `Γ₁(N)`

`CuspForm.exists_strictMono_qExpansion_coeff_bijective`: for `N ≥ 1` and the space `S` of cusp
forms of weight `k` on `Γ₁(N)`, of dimension `r`, there are indices `0 < n 1 < ⋯ < n r` such that
`f ↦ (a_{n 1}(f), …, a_{n r}(f))`, with `a_m(f)` the `m`-th `q`-expansion coefficient, is a
bijection `S → ℂ^r`.
-/

public section

set_option autoImplicit false

open UpperHalfPlane
open scoped MatrixGroups

namespace CuspForm

/-- The `m`-th coefficient of the period-`1` `q`-expansion, as a linear form on the cusp forms of
weight `k` on `Γ₁(N)`. -/
private noncomputable def qExpansionCoeffDual (N : ℕ) (k : ℤ) (m : ℕ) :
    Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma1 N) k) where
  toFun f := (qExpansion 1 f).coeff m
  map_add' f g := by
    have h1 : (1 : ℝ) ∈
        (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      simp [CongruenceSubgroup.strictPeriods_Gamma1]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos h1 f g, map_add]
  map_smul' c f := by
    have h1 : (1 : ℝ) ∈
        (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      simp [CongruenceSubgroup.strictPeriods_Gamma1]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1 c f, map_smul, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

/-- **Finitely many coefficients determine a cusp form on `Γ₁(N)`.** For `N ≥ 1`, let `S` be the
space of cusp forms of weight `k` on `Γ₁(N)`, of finite dimension `r`
(`CuspForm.instFiniteDimensionalGamma1`). There are indices `0 < n 1 < ⋯ < n r` such that the map
`S → ℂ^r` sending `f` to the coefficients `a_{n 1}(f), …, a_{n r}(f)` of its period-`1`
`q`-expansion is a bijection. The coefficient maps separate the points of `S`, by the Sturm bound
(`ModularForm.sturm_bound_Gamma1`), so `r` of them give coordinates
(`Module.Dual.exists_strictMono_bijective_of_forall_apply_eq_zero`); none of these is the constant
coefficient, which vanishes on cusp forms. -/
theorem exists_strictMono_qExpansion_coeff_bijective (N : ℕ) [NeZero N] (k : ℤ) :
    ∃ n : Fin (Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma1 N) k)) → ℕ,
      StrictMono n ∧ (∀ j, 0 < n j) ∧
        Function.Bijective fun (f : CuspForm (CongruenceSubgroup.Gamma1 N) k) j =>
          (qExpansion 1 f).coeff (n j) := by
  have h1 : (1 : ℝ) ∈
      (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma1]
  have hsep : ∀ f : CuspForm (CongruenceSubgroup.Gamma1 N) k,
      (∀ m, qExpansionCoeffDual N k m f = 0) → f = 0 := by
    intro f hf
    refine toModularFormₗ_injective ?_
    rw [map_zero]
    refine ModularForm.sturm_bound_Gamma1 N _ fun m _ => ?_
    exact hf m
  obtain ⟨n, hmono, hbij⟩ :=
    Module.Dual.exists_strictMono_bijective_of_forall_apply_eq_zero (qExpansionCoeffDual N k) hsep
  refine ⟨n, hmono, fun j => Nat.pos_of_ne_zero fun hj => ?_, hbij⟩
  obtain ⟨f, hf⟩ := hbij.2 (Pi.single j 1)
  have h0 := congrFun hf j
  simp only [Pi.single_eq_same] at h0
  change (qExpansion 1 f).coeff (n j) = 1 at h0
  rw [hj, CuspFormClass.qExpansion_coeff_zero f one_pos h1] at h0
  exact zero_ne_one h0

end CuspForm

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MultigroupSISThreshold
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the multigroup SIS threshold

* **Uniqueness.** One group with no contacts and recovery rate `1` (`I' = -I`): every solution
  from `1/2` is `e^{-t}/2`.
* **Critical die-out.** At `R₀ = 1`: one group with self-contact rate `1` (`I' = -I²`), and two
  groups contacting each other at rate `1` (an irreducible contact matrix), both with recovery
  rate `1`. In both, the trajectory `1/(t + 2)` (in every group) solves the system, and the theorem
  gives that it tends to `0`.
* **Endemic attraction.** For two groups with no self-contact, unit cross-contact rates in both
  directions and recovery rate `1/2`, the solution from `(1, 0)` tends to `(1/2, 1/2)`.
  The all-zero solution does not.
* **`R₀ ≤ 1` is needed.** One group with self-contact rate `2` and recovery rate `1`, so
  `R₀ = 2`: the constant state `1/2` is an equilibrium, so it does not tend to `0`.
-/

open Real Filter Set Matrix
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.MultigroupSISThreshold

open MathlibExt.Biology.Ecology
open Domains.Biology.Epidemiology.MultigroupSISThreshold

/-! ### Uniqueness: `I' = -I` -/

/-- The trajectory `e^{-t}/2` of one group. -/
noncomputable def decay (t : ℝ) : Fin 1 → ℝ := fun _ => exp (-t) / 2

/-- `e^{-t}/2` solves `I' = -I` (contact matrix `0`, recovery rate `1`), derivative computed
directly. -/
theorem isSolution_decay :
    LevinsNetwork.IsSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) decay := by
  refine ⟨fun t _ => hasDerivAt_pi.2 fun i => ?_⟩
  have h := ((hasDerivAt_neg t).exp).div_const 2
  refine h.congr_deriv ?_
  simp only [LevinsNetwork.field, zero_mulVec, Pi.zero_apply, mul_zero, zero_sub, one_mul, decay]
  ring

/-- Every solution of `I' = -I` from `1/2` is `e^{-t}/2`, by the uniqueness clause. -/
example (J : ℝ → Fin 1 → ℝ) (hJ : LevinsNetwork.IsSolution 0 (fun _ => 1) J)
    (hJ0 : J 0 = fun _ => 1 / 2) (t : ℝ) (ht : 0 ≤ t) : J t = decay t := by
  obtain ⟨I, -, -, -, huniq⟩ := exists_unique_solution (0 : Matrix (Fin 1) (Fin 1) ℝ)
    (fun _ => 1) (fun _ _ => le_rfl) (fun _ => one_pos) (fun _ => 1 / 2) (fun _ => by norm_num)
  rw [huniq J hJ0 hJ t ht, huniq decay (by funext; simp [decay]) isSolution_decay t ht]

/-! ### Critical die-out at `R₀ = 1` -/

/-- The trajectory `1/(t + 2)`. -/
noncomputable def crit (t : ℝ) : ℝ := (t + 2)⁻¹

theorem crit_zero : crit 0 = 1 / 2 := by norm_num [crit]

theorem crit_mem_Icc {t : ℝ} (ht : 0 ≤ t) : crit t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold crit; positivity, ?_⟩
  exact inv_le_one_of_one_le₀ (by linarith)

/-- `crit' = -crit²` at every `t ≥ 0`. -/
theorem hasDerivAt_crit {t : ℝ} (ht : 0 ≤ t) : HasDerivAt crit (-(crit t * crit t)) t := by
  have hne : t + 2 ≠ 0 := by linarith
  have h := ((hasDerivAt_id t).add_const 2).inv hne
  refine h.congr_deriv ?_
  simp only [id, crit]
  field_simp

/-- One group with self-contact rate `1`. -/
def C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]

theorem C₁_nonneg : ∀ i j, 0 ≤ C₁ i j := by
  intro i j; fin_cases i; fin_cases j; norm_num [C₁]

/-- `R₀ = 1` for `C₁` with recovery rate `1`. -/
theorem persistenceNumber_C₁ : LevinsNetwork.persistenceNumber C₁ (fun _ => 1) = 1 := by
  rw [LevinsNetwork.persistenceNumber_of_rowSum (c := 1) C₁_nonneg
    (fun i => by fin_cases i; simp [C₁]) one_pos, div_one]

/-- `1/(t + 2)` solves `I' = (1 - I) I - I = -I²`. -/
theorem isSolution_crit₁ : LevinsNetwork.IsSolution C₁ (fun _ => 1) fun t _ => crit t := by
  refine ⟨fun t ht => hasDerivAt_pi.2 fun i => (hasDerivAt_crit ht).congr_deriv ?_⟩
  simp only [LevinsNetwork.field, mulVec, dotProduct, Fin.sum_univ_one, C₁, of_apply,
    cons_val', cons_val_fin_one, empty_val', one_mul]
  ring

/-- Critical die-out for one group: `1/(t + 2) → 0` by the theorem, at `R₀ = 1` exactly. -/
example : Tendsto (fun t => fun _ : Fin 1 => crit t) atTop (𝓝 0) :=
  tendsto_zero_of_persistenceNumber_le_one C₁ (fun _ => 1) C₁_nonneg (Or.inr inferInstance)
    (fun _ => one_pos) persistenceNumber_C₁.le _ isSolution_crit₁
    (fun _ => crit_mem_Icc le_rfl)

/-- Two groups contacting each other at rate `1`. -/
def C₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem C₂_nonneg : ∀ i j, 0 ≤ C₂ i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [C₂]

/-- `C₂` is irreducible: it is positive off the diagonal and `C₂²` is positive on it. -/
theorem isIrreducible_C₂ : C₂.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos C₂_nonneg]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, two_pos, by norm_num [C₂, sq, mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, one_pos, by norm_num [C₂]⟩
  · exact ⟨1, one_pos, by norm_num [C₂]⟩
  · exact ⟨2, two_pos, by norm_num [C₂, sq, mul_apply, Fin.sum_univ_two]⟩

/-- `R₀ = 1` for `C₂` with recovery rate `1`. -/
theorem persistenceNumber_C₂ : LevinsNetwork.persistenceNumber C₂ (fun _ => 1) = 1 := by
  rw [LevinsNetwork.persistenceNumber_of_rowSum (c := 1) C₂_nonneg
    (fun i => by fin_cases i <;> norm_num [C₂, Fin.sum_univ_two]) one_pos, div_one]

/-- The uniform trajectory `I_i(t) = 1/(t + 2)` solves `I_i' = (1 - I_i) I_j - I_i = -I_i²`. -/
theorem isSolution_crit₂ : LevinsNetwork.IsSolution C₂ (fun _ => 1) fun t _ => crit t := by
  refine ⟨fun t ht => hasDerivAt_pi.2 fun i => (hasDerivAt_crit ht).congr_deriv ?_⟩
  fin_cases i <;>
  · simp only [LevinsNetwork.field, mulVec, dotProduct, Fin.sum_univ_two, C₂, of_apply]
    norm_num
    ring

/-- Critical die-out for two groups with an irreducible contact matrix. -/
example : Tendsto (fun t => fun _ : Fin 2 => crit t) atTop (𝓝 0) :=
  tendsto_zero_of_persistenceNumber_le_one C₂ (fun _ => 1) C₂_nonneg (Or.inl isIrreducible_C₂)
    (fun _ => one_pos) persistenceNumber_C₂.le _ isSolution_crit₂
    (fun _ => crit_mem_Icc le_rfl)

/-! ### `R₀ ≤ 1` is needed -/

/-- One group with self-contact rate `2`. -/
def C₃ : Matrix (Fin 1) (Fin 1) ℝ := !![2]

theorem C₃_nonneg : ∀ i j, 0 ≤ C₃ i j := by
  intro i j; fin_cases i; fin_cases j; norm_num [C₃]

/-- `R₀ = 2` for `C₃` with recovery rate `1`. -/
theorem persistenceNumber_C₃ : LevinsNetwork.persistenceNumber C₃ (fun _ => 1) = 2 := by
  rw [LevinsNetwork.persistenceNumber_of_rowSum (c := 2) C₃_nonneg
    (fun i => by fin_cases i; simp [C₃]) one_pos, div_one]

/-- With `R₀ = 2`, the constant state `1/2` solves the system (`(1 - 1/2) · 2 · 1/2 = 1/2`) and
does not tend to `0`. -/
example : LevinsNetwork.IsSolution C₃ (fun _ => 1) (fun _ _ => 1 / 2) ∧
    ¬ Tendsto (fun _ : ℝ => fun _ : Fin 1 => (1 / 2 : ℝ)) atTop (𝓝 0) := by
  refine ⟨⟨fun t _ => hasDerivAt_pi.2 fun i => (hasDerivAt_const t _).congr_deriv ?_⟩, ?_⟩
  · simp only [LevinsNetwork.field, mulVec, dotProduct, Fin.sum_univ_one, C₃, of_apply,
      cons_val', cons_val_fin_one, empty_val']
    norm_num
  · intro h
    have h0 := tendsto_nhds_unique h tendsto_const_nhds
    have := congrFun h0 0
    norm_num at this

/-! ### Endemic attraction above threshold, including a nonzero boundary state -/

open WantedExt.Biology.Epidemiology.MultigroupSISThresholdWanted

-- The matrix has rank two, so this is not proportionate mixing. Uniqueness identifies the
-- abstract equilibrium with the explicit one, and attraction applies even though I₂(0) = 0.
example : ∃ I : ℝ → Fin 2 → ℝ, I 0 = ![1, 0] ∧ LevinsNetwork.IsSolution C₂ (fun _ => 1 / 2) I ∧
    Tendsto I atTop (𝓝 (fun _ => 1 / 2)) := by
  have he (i : Fin 2) : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : 1 < LevinsNetwork.persistenceNumber C₂ (fun _ => 1 / 2) := by
    rw [LevinsNetwork.persistenceNumber_of_rowSum (c := 1) C₂_nonneg
      (fun i => by fin_cases i <;> norm_num [C₂, Fin.sum_univ_two]) (he 0)]
    norm_num
  obtain ⟨E, -, -, huniq, hlim⟩ := exists_endemic_of_one_lt_persistenceNumber
    C₂ (fun _ => 1 / 2) isIrreducible_C₂ he hR
  have hhalf : (fun _ : Fin 2 => (1 / 2 : ℝ)) = E := by
    refine huniq _ (fun _ => by constructor <;> norm_num) ?_
    funext i
    fin_cases i <;> norm_num [LevinsNetwork.field, C₂, mulVec, dotProduct, Fin.sum_univ_two]
  have hx (i : Fin 2) : (![1, 0] : Fin 2 → ℝ) i ∈ Icc 0 1 := by fin_cases i <;> norm_num
  obtain ⟨I, hI0, hI, -, -⟩ := exists_unique_solution C₂ _ C₂_nonneg he ![1, 0] hx
  refine ⟨I, hI0, hI, hhalf ▸ hlim I hI (hI0 ▸ hx) ?_⟩
  intro hz
  have := congrFun (hI0.symm.trans hz) 0
  norm_num at this

-- At the excluded initial state the same parameters instead give the constant zero solution.
example : LevinsNetwork.IsSolution C₂ (fun _ => 1 / 2) (fun _ => 0) ∧
    ¬ Tendsto (fun _ : ℝ => (0 : Fin 2 → ℝ)) atTop (𝓝 (fun _ => 1 / 2)) := by
  refine ⟨⟨fun t _ => by simpa using hasDerivAt_const t (0 : Fin 2 → ℝ)⟩, fun h => ?_⟩
  have := congrFun (tendsto_nhds_unique h tendsto_const_nhds) 0
  norm_num at this

end DomainsTest.Biology.Epidemiology.MultigroupSISThreshold

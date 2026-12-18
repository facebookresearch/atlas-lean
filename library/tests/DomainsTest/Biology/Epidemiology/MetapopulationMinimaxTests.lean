/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MetapopulationMinimax
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the minimax growth rate of a metapopulation epidemic

* Two groups with contact rates `(1, 2)` and recovery rates `(1/4, 1/4)`: `χ = 5/12`,
  `π* = (2/3, 1/3)` and `Q* = [[-1/2, 1/2], [1, -1]]`, and every irreducible migration of the
  infectives grows at rate `5/12` against `π*`.
* One group: `χ = β - γ`, `π* = 1`, and the zero matrix is a migration rate matrix, with
  growth rate `β - γ`.
* At the boundary `γ_j = -χ`, `π*` leaves `𝒮`.
* Two groups with contact rates `(1, 1)` and recovery rates `(1, 2)`: `χ = -1`, and some
  distribution of susceptibles makes every migration of the infectives decline.
* Two groups with contact rates `(1, 1)` and recovery rates `(0, 3)`: `χ = -1`, but the infimum of
  the suprema is not negative, so the second item of `minimax_growthRate` needs positive recovery
  rates.
-/

@[expose] public section

open Domains.Biology.Epidemiology.MetapopulationMinimax

namespace DomainsTest.Biology.Epidemiology.MetapopulationMinimax

/-! ### Two groups with a saddle point -/

private theorem minimaxRate₁ : minimaxRate (![1, 2] : Fin 2 → ℝ) ![1 / 4, 1 / 4] = 5 / 12 := by
  norm_num [minimaxRate, Fin.sum_univ_two]

private theorem optimalDistribution₁ :
    optimalDistribution (![1, 2] : Fin 2 → ℝ) ![1 / 4, 1 / 4] = ![2 / 3, 1 / 3] := by
  funext i
  simp only [optimalDistribution, minimaxRate₁]
  fin_cases i <;> norm_num

example : saddleMigration (![1, 2] : Fin 2 → ℝ) = !![-1 / 2, 1 / 2; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [saddleMigration, Finset.sum_erase_eq_sub, Fin.sum_univ_two]

/-- Against `π* = (2/3, 1/3)`, every irreducible migration of the infectives grows at `5/12`. -/
example (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q ∈ migrationRateMatrices) :
    growthRate ![1, 2] ![1 / 4, 1 / 4] ![2 / 3, 1 / 3] Q = 5 / 12 := by
  have hβ : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp
  have hγ : ∀ i, -minimaxRate (![1, 2] : Fin 2 → ℝ) ![1 / 4, 1 / 4] <
      (![1 / 4, 1 / 4] : Fin 2 → ℝ) i := fun i => by
    rw [minimaxRate₁]
    fin_cases i <;> simp <;> norm_num
  obtain ⟨hmem, -, h⟩ := (minimax_growthRate hβ).1 hγ
  rw [← optimalDistribution₁, (h _ hmem Q hQ).2.2, minimaxRate₁]

/-! ### One group -/

example (b g : ℝ) (hb : 0 < b) :
    minimaxRate (fun _ : Fin 1 => b) (fun _ => g) = b - g ∧
      optimalDistribution (fun _ : Fin 1 => b) (fun _ => g) = (fun _ => 1) ∧
      growthRate (fun _ : Fin 1 => b) (fun _ => g) (fun _ => 1) 0 = b - g := by
  have hb' := hb.ne'
  have hχ : minimaxRate (fun _ : Fin 1 => b) (fun _ => g) = b - g := by
    simp only [minimaxRate, Finset.univ_unique, Finset.sum_singleton, inv_inv]
    rw [sub_mul, one_mul, div_mul_cancel₀ g hb']
  have hπ : optimalDistribution (fun _ : Fin 1 => b) (fun _ => g) = (fun _ => 1) := by
    funext i
    simp only [optimalDistribution, hχ, add_sub_cancel, div_self hb']
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ migrationRateMatrices :=
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => by simp,
      MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero fun i j hij =>
        absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨hmem, -, hsaddle⟩ := (minimax_growthRate (β := fun _ : Fin 1 => b) (γ := fun _ => g)
    fun _ => hb).1 ((minimax_growthRate (β := fun _ : Fin 1 => b) (γ := fun _ => g)
      fun _ => hb).2.2 g fun _ => rfl).1
  refine ⟨hχ, hπ, ?_⟩
  rw [← hπ, (hsaddle _ hmem 0 h0).2.2, hχ]

/-! ### The boundary `γ_j = -χ` -/

example : optimalDistribution (![1, 1] : Fin 2 → ℝ) ![0, 1] ∉ susceptibleDistributions := by
  have hχ : minimaxRate (![1, 1] : Fin 2 → ℝ) ![0, 1] = 0 := by
    simp [minimaxRate, Fin.sum_univ_two]
  rintro ⟨hpos, -⟩
  have := hpos 0
  simp [optimalDistribution, hχ] at this

/-! ### Two groups where the epidemic can be made to decline -/

example : ⨅ π ∈ susceptibleDistributions, ⨆ Q ∈ migrationRateMatrices,
    (growthRate (![1, 1] : Fin 2 → ℝ) ![1, 2] π Q : EReal) < 0 := by
  have hβ : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp
  have hγ : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp
  have hχ : minimaxRate (![1, 1] : Fin 2 → ℝ) ![1, 2] < 0 := by
    norm_num [minimaxRate, Fin.sum_univ_two]
  exact (minimax_growthRate hβ).2.1 hγ hχ

/-! ### A zero recovery rate -/

-- With contact rates `(1, 1)` and recovery rates `(0, 3)`, `χ = -1 < 0`, yet against every
-- distribution `π ∈ 𝒮` the infectives reach growth rates arbitrarily close to `π 0 > 0` by
-- leaving group `0` slowly.
example : minimaxRate (![1, 1] : Fin 2 → ℝ) ![0, 3] < 0 ∧
    ¬ (⨅ π ∈ susceptibleDistributions, ⨆ Q ∈ migrationRateMatrices,
      (growthRate (![1, 1] : Fin 2 → ℝ) ![0, 3] π Q : EReal) < 0) := by
  refine ⟨by norm_num [minimaxRate, Fin.sum_univ_two], ?_⟩
  rw [not_lt]
  refine le_iInf₂ fun π hπ => ?_
  -- the migration `[[-ε, ε], [1, -1]]`
  have hmem : ∀ ε : ℝ, 0 < ε → (!![-ε, ε; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ∈
      migrationRateMatrices := fun ε hε =>
    ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [hε.le],
      fun i => by fin_cases i <;> simp [Fin.sum_univ_two],
      MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [hε.ne']⟩
  have hbound : ∀ ε : ℝ, 0 < ε → ((π 0 - ε : ℝ) : EReal) ≤ ⨆ Q ∈ migrationRateMatrices,
      (growthRate (![1, 1] : Fin 2 → ℝ) ![0, 3] π Q : EReal) := by
    intro ε hε
    have h := le_growthRate (β := (![1, 1] : Fin 2 → ℝ)) (γ := ![0, 3]) (π := π) (hmem ε hε) 0
    simp only [Matrix.cons_val_zero, one_mul, sub_zero, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one] at h
    refine le_trans ?_ (le_iSup₂ (f := fun Q _ =>
      (growthRate (![1, 1] : Fin 2 → ℝ) ![0, 3] π Q : EReal)) _ (hmem ε hε))
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hπ0 := hπ.1 0
  have := hbound (π 0) hπ0
  simpa using this

end DomainsTest.Biology.Epidemiology.MetapopulationMinimax

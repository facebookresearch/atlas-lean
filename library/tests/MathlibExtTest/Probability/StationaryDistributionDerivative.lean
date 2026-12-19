/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StationaryDistributionDerivative
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tests for the Poisson equation and the derivative of a unique stationary distribution

* The two-state swap chain `!![0, 1; 1, 0]` is periodic, so its powers do not converge, but
  `(1/2, 1/2)` is its only stationary distribution: the invariant vector `(3, 3)` is
  `6 • (1/2, 1/2)`, and the Poisson equation `h - P h = (1, -1)` has a solution.
* The two-state chain `!![1/2, 1/2; 1/2 + w, 1/2 - w]` has the stationary distribution
  `((1/2 + w) / (1 + w), (1/2) / (1 + w))` for `w > -1/2`. The derivative formula gives the
  derivative `1/2` of its first entry at `w = 0`, with the Poisson solution `h = (1, 0)`, as the
  quotient rule does.
-/

open Matrix Filter Topology MathlibExt.Probability

namespace MathlibExtTest.Probability.StationaryDistributionDerivative

/-- The swap chain on two states. -/
def swapChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swapChain_mem : swapChain ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
  all_goals simp [swapChain]

theorem swapChain_unique (v : Fin 2 → ℝ) (_ : ∀ s, 0 ≤ v s) (h1 : ∑ s, v s = 1)
    (hv : v ᵥ* swapChain = v) : v = ![1 / 2, 1 / 2] := by
  have h0 := congrFun hv 0
  simp [swapChain, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  funext s
  fin_cases s <;> simp <;> linarith

/-- An invariant vector of the swap chain is a multiple of `(1/2, 1/2)`. -/
example : (![3, 3] : Fin 2 → ℝ) = (6 : ℝ) • ![1 / 2, 1 / 2] := by
  have h := eq_smul_of_vecMul_eq_self swapChain_mem swapChain_unique (v := ![3, 3]) (by
    funext s
    fin_cases s <;> simp [swapChain, vecMul, dotProduct, Fin.sum_univ_two])
  rw [h]
  norm_num [Fin.sum_univ_two]

/-- The Poisson equation of the swap chain is solvable for a centered right-hand side. -/
example : ∃ h : Fin 2 → ℝ, h - swapChain *ᵥ h = ![1, -1] :=
  exists_sub_mulVec_eq swapChain_mem
    ⟨by norm_num [Fin.sum_univ_two], by
      funext s
      fin_cases s <;> simp [swapChain, vecMul, dotProduct, Fin.sum_univ_two]⟩
    swapChain_unique (by norm_num [dotProduct, Fin.sum_univ_two])

/-- A two-state chain depending on `w`. -/
noncomputable def chain (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2 + w, 1 / 2 - w]

/-- Its stationary distribution for `w > -1/2`. -/
noncomputable def stat (w : ℝ) : Fin 2 → ℝ := ![(1 / 2 + w) / (1 + w), 1 / 2 / (1 + w)]

theorem stat_spec {w : ℝ} (hw : -1 / 2 < w) :
    (∀ s, 0 ≤ stat w s) ∧ ∑ s, stat w s = 1 ∧ stat w ᵥ* chain w = stat w := by
  have h1 : 0 < 1 + w := by linarith
  refine ⟨fun s => ?_, ?_, ?_⟩
  · fin_cases s
    · exact div_nonneg (by simp; linarith) h1.le
    · exact div_nonneg (by norm_num) h1.le
  · simp only [stat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · funext s
    fin_cases s <;> simp [stat, chain, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;>
      ring

/-- The derivative formula gives `d/dw ((1/2 + w) / (1 + w)) = 1/2` at `w = 0`. -/
example : HasDerivAt (fun w => stat w ⬝ᵥ ![1, 0]) (1 / 2) 0 := by
  have hP : ∀ s t, HasDerivAt (fun w => chain w s t)
      ((!![0, 0; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) s t) 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;> simp only [chain, of_apply, cons_val', empty_val',
      cons_val_fin_one]
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
    · simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 / 2 : ℝ)
  have hκ : ∀ᶠ w in 𝓝 (0 : ℝ),
      (∀ s, 0 ≤ stat w s) ∧ ∑ s, stat w s = 1 ∧ stat w ᵥ* chain w = stat w := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with w hw
    exact stat_spec hw
  have huniq : ∀ v : Fin 2 → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* chain 0 = v →
      v = stat 0 := by
    intro v _ h1 hv
    have h0 := congrFun hv 0
    simp [chain, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    funext s
    fin_cases s <;> simp [stat] <;> linarith
  have h := hasDerivAt_dotProduct_stationary hP hκ huniq (f := ![1, 0]) (h := ![1, 0]) (by
    funext s
    fin_cases s <;> simp [chain, stat, dotProduct, Fin.sum_univ_two])
  convert h using 1
  simp [stat, mulVec, dotProduct, Fin.sum_univ_two]

end MathlibExtTest.Probability.StationaryDistributionDerivative

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A data-processing inequality for log-ratios

For a column-stochastic nonnegative matrix `P` and positive vectors `p`, `V`, pushing forward by
`P` can only increase `∑ i, p i * log (V i / p i)`:
`∑ i, p i log (V i / p i) ≤ ∑ j, (P p) j log ((P V) j / (P p) j)`. Equivalently, the relative
entropy `∑ p log (p / V)` does not increase under the stochastic map `P` (data processing), by
Jensen's inequality for `log` on each output coordinate.

## Main results

* `Real.sum_mul_log_div_le_sum_mul_log_div_of_stochastic`
-/

@[expose] public section

open Finset

namespace Real

/-- For `P` nonnegative with column sums `1` and positive `p`, `V`, with positive output row masses
`(P p) j > 0`, `∑ i, p i * log (V i / p i) ≤ ∑ j, (P p) j * log ((P V) j / (P p) j)` where
`(P p) j = ∑ i, P j i * p i`. The rowwise Jensen argument needs each output row mass positive. -/
theorem sum_mul_log_div_le_sum_mul_log_div_of_stochastic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : κ → ι → ℝ) (p V : ι → ℝ)
    (hP_nonneg : ∀ j i, 0 ≤ P j i)
    (hP_stoch : ∀ i, ∑ j : κ, P j i = 1)
    (hp_pos : ∀ i, 0 < p i)
    (hV_pos : ∀ i, 0 < V i)
    (hp'_pos : ∀ j, 0 < ∑ i : ι, P j i * p i) :
    ∑ i : ι, p i * Real.log (V i / p i) ≤
    ∑ j : κ, (∑ i : ι, P j i * p i) *
      Real.log ((∑ i : ι, P j i * V i) / (∑ i : ι, P j i * p i)) := by
  have hconcave : ConcaveOn ℝ (Set.Ioi 0) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn
  have jensen_step : ∀ j : κ,
      ∑ i : ι, P j i * p i * Real.log (V i / p i) ≤
      (∑ i : ι, P j i * p i) * Real.log ((∑ i : ι, P j i * V i) / (∑ i : ι, P j i * p i)) := by
    intro j
    have hpj_pos : 0 < ∑ i : ι, P j i * p i := hp'_pos j
    set w := fun i => P j i * p i / (∑ i : ι, P j i * p i) with hw_def
    have hw_nonneg : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ w i := by
      intro i _
      exact div_nonneg (mul_nonneg (hP_nonneg j i) (le_of_lt (hp_pos i))) (le_of_lt hpj_pos)
    have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
      simp only [hw_def]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hpj_pos)
    have hpts : ∀ i ∈ Finset.univ, V i / p i ∈ Set.Ioi (0 : ℝ) := by
      intro i _
      exact Set.mem_Ioi.mpr (div_pos (hV_pos i) (hp_pos i))
    have jensen := hconcave.le_map_sum hw_nonneg hw_sum hpts
    have lhs_eq : ∑ i ∈ Finset.univ, w i • Real.log (V i / p i) =
        (∑ i : ι, P j i * p i * Real.log (V i / p i)) / (∑ i : ι, P j i * p i) := by
      simp only [hw_def, smul_eq_mul, Finset.sum_div]
      congr 1
      ext i
      ring
    have rhs_eq : Real.log (∑ i ∈ Finset.univ, w i • (V i / p i)) =
        Real.log ((∑ i : ι, P j i * V i) / (∑ i : ι, P j i * p i)) := by
      congr 1
      simp only [hw_def, smul_eq_mul]
      have heq : ∀ i : ι, P j i * p i / (∑ i, P j i * p i) * (V i / p i) =
          P j i * V i / (∑ i, P j i * p i) := by
        intro i
        have hpi_ne : p i ≠ 0 := ne_of_gt (hp_pos i)
        field_simp
      simp_rw [heq, ← Finset.sum_div]
    rw [lhs_eq, rhs_eq] at jensen
    linarith [mul_comm (log ((∑ i, P j i * V i) / ∑ i, P j i * p i)) (∑ i, P j i * p i),
              (div_le_iff₀ hpj_pos).mp jensen]
  have swap_sum : ∑ i : ι, p i * Real.log (V i / p i) =
      ∑ j : κ, ∑ i : ι, P j i * p i * Real.log (V i / p i) := by
    rw [Finset.sum_comm]
    congr 1
    ext i
    simp_rw [show ∀ j : κ, P j i * p i * Real.log (V i / p i) =
        P j i * (p i * Real.log (V i / p i)) from fun j => by ring]
    rw [← Finset.sum_mul, hP_stoch i, one_mul]
  rw [swap_sum]
  exact Finset.sum_le_sum (fun j _ => jensen_step j)

end Real

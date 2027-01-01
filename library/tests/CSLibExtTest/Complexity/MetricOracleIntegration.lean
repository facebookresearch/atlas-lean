/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MetricOracleIntegration
import Mathlib.Tactic

/-! # Two sites with unequal weights

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3, Proposition 2.25, pp. 24–25, considers all bounded score oracles. These two-point examples instead test the exact metric-promised radius. -/

open Cslib.Complexity.MetricOracleIntegration Finset
namespace MetricOracleIntegrationTest

noncomputable section

local instance sites : PseudoMetricSpace (Fin 2) :=
  PseudoMetricSpace.induced (fun i : Fin 2 ↦ (i.val : ℝ)/4) inferInstance

private noncomputable def cost (S : Finset (Fin 2)) : ℝ :=
  (3/4)*radius S 0 + (1/4)*radius S 1

-- First location has weight 3/4 and the sites are distance 1/4 apart. With one probe,
-- choosing the heavier site gives a radius of 1/16, versus 3/16 at the lighter site.
example : cost ∅ = 1/2 ∧ cost {0} = 1/16 ∧ cost {1} = 3/16 ∧ cost univ = 0 := by
  have inf2 (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
    apply le_antisymm (le_min (inf'_le _ (mem_univ _)) (inf'_le _ (mem_univ _)))
    apply le_inf'; intro j _; fin_cases j <;> simp
  have h₁ : dist (1 : Fin 2) 0 = 1/4 := by
    change dist (((1 : Fin 2).val : ℝ)/4) (((0 : Fin 2).val : ℝ)/4) = _
    norm_num [Real.dist_eq]
  have h₀ := (dist_comm (0 : Fin 2) 1).trans h₁
  norm_num [cost,clipped,inf2,h₁,h₀]

-- Constant data at zero on a queried site have a smaller compatible range than at 1/2:
-- at its neighbor the interval is [0,1/4], not [1/4,3/4].
example : lower {0} (fun _ : Fin 2 ↦ 0) 1 = 0 ∧ upper {0} (fun _ : Fin 2 ↦ 0) 1 = 1/4 := by
  have sup2 (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
    apply le_antisymm _ (max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _)))
    apply sup'_le; intro j _; fin_cases j <;> simp
  have h₁ : dist (1 : Fin 2) 0 = 1/4 := by
    change dist (((1 : Fin 2).val : ℝ)/4) (((0 : Fin 2).val : ℝ)/4) = _
    norm_num [Real.dist_eq]
  norm_num [lower,upper,sup2,h₁]

private def wt (i : Fin 2) : ℝ := if i = 0 then 3/4 else 1/4

private lemma wt_nonneg (i : Fin 2) : 0 ≤ wt i := by unfold wt; split_ifs <;> norm_num

private lemma d10 : dist (1 : Fin 2) 0 = 1/4 := by
  change dist (((1 : Fin 2).val : ℝ)/4) (((0 : Fin 2).val : ℝ)/4) = _
  norm_num [Real.dist_eq]

private lemma d01 : dist (0 : Fin 2) 1 = 1/4 := (dist_comm _ _).trans d10

private lemma sup2' (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm _ (max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _)))
  apply sup'_le; intro j _; fin_cases j <;> simp

private lemma inf2' (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm (le_min (inf'_le _ (mem_univ _)) (inf'_le _ (mem_univ _)))
  apply le_inf'; intro j _; fin_cases j <;> simp

private lemma wcost (S : Finset (Fin 2)) : ∑ x, wt x * radius S x = cost S := by
  simp [Fin.sum_univ_two, wt, cost]

private lemma costs : cost ∅ = 1/2 ∧ cost {0} = 1/16 ∧ cost {1} = 3/16 := by
  norm_num [cost, clipped, inf2', d10, d01]

-- Querying site `0` on the constant-half transcript: the compatible weighted integrals range
-- over `[7/16, 9/16]`.
example : ∑ x, wt x * lower {0} (fun _ ↦ 1/2) x = 7/16 ∧
    ∑ x, wt x * upper {0} (fun _ ↦ 1/2) x = 9/16 := by
  norm_num [Fin.sum_univ_two, wt, lower, upper, sup2', d10]

-- The midpoint tree on `{0}` queries exactly `[0]` on the constant-half oracle and returns `1/2`.
example : run (midpoint {0} wt) (fun _ ↦ 1/2) = ([0], 1/2) := by
  have hu : Function.update (fun _ : Fin 2 ↦ (1/2 : ℝ)) 0 (1/2) = fun _ ↦ 1/2 := by
    funext j; by_cases h : j = 0 <;> simp [h]
  simp only [Cslib.Complexity.MetricOracleIntegration.midpoint, Finset.toList_singleton, collect, run,
    _root_.Complexity.AdaptiveOracleAverage.run, Prod.swap, hu]
  norm_num [Fin.sum_univ_two, wt, lower, upper, sup2', d10]

-- With one query, the exact minimax radius on this fixture is `1/16`: the midpoint tree
-- of `minimax` achieves it, and every tree using at most one probe on the constant-half
-- transcript has error at least `1/16` on some admissible oracle.
example : ∃ S : Finset (Fin 2), S.card ≤ 1 ∧ ∑ x, wt x * radius S x = 1/16 ∧
    (∀ f, Good f → |(run (midpoint S wt) f).2 - ∑ x, wt x * f x| ≤ 1/16) ∧
    ∀ P : Query (Fin 2), (run P (fun _ ↦ 1/2)).1.length ≤ 1 →
      ∃ f, Good f ∧ 1/16 ≤ |(run P f).2 - ∑ x, wt x * f x| := by
  obtain ⟨S, hS, best, up, low⟩ := minimax wt wt_nonneg 1
  have hv : ∑ x, wt x * radius S x = 1/16 := by
    apply le_antisymm
    · have := best {0} (by simp); rwa [wcost {0}, costs.2.1] at this
    · rw [wcost]
      rcases (by decide : ∀ T : Finset (Fin 2), T.card ≤ 1 → T = ∅ ∨ T = {0} ∨ T = {1}) S hS
        with rfl | rfl | rfl <;> norm_num [costs.1, costs.2.1, costs.2.2]
  refine ⟨S, hS, hv, fun f hf => hv ▸ (up f hf).2, fun P hP => ?_⟩
  obtain ⟨f, hf, h⟩ := low P hP
  exact ⟨f, hf, hv ▸ h⟩

end
end MetricOracleIntegrationTest

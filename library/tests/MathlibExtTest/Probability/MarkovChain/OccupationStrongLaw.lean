/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.OccupationStrongLaw
import MathlibExt.Probability.FiniteMarkovChainConstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A periodic chain started away from stationarity -/

open MeasureTheory Filter Finset
open scoped Topology
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction

namespace OccupationStrongLawTest

private def swapChain : StochasticMatrix 1 where
  prob i j := if i = j then 0 else 1
  nonneg _ _ := by split <;> norm_num
  row_sum i := by
    change (∑ j : Fin 2, if i = j then (0 : ℝ) else 1) = 1
    fin_cases i <;> norm_num [Fin.sum_univ_two]

private lemma irreducible : swapChain.IsIrreducible := by
  intro i j
  have two (g : Fin (1 + 1) → ℝ) : ∑ k, g k = g 0 + g 1 := Fin.sum_univ_two g
  fin_cases i <;> fin_cases j
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, swapChain, two]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, swapChain, two]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, swapChain, two]⟩
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, swapChain, two]⟩

private noncomputable def uniform : StochasticMatrix.Distribution 1 where
  val _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by change (∑ _ : Fin 2, (1 / 2 : ℝ)) = 1; norm_num

-- The period-two chain spends half its time at zero from either starting state. On the same
-- paths, every observable has time average equal to the arithmetic mean of its two values.
example (a : Fin 2) :
    ∀ᵐ ω ∂markovChainMeasure (finiteChainKernel swapChain) (Measure.dirac a),
      Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, if ω k = 0 then (1 : ℝ) else 0) / n) atTop
          (𝓝 (1 / 2)) ∧
      ∀ f : Fin 2 → ℝ, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, f (ω k)) / n) atTop
          (𝓝 ((f 0 + f 1) / 2)) := by
  have hπ : swapChain.IsStationary uniform := by
    intro j
    change (∑ i : Fin 2, (1 / 2 : ℝ) * (if i = j then 0 else 1)) = 1 / 2
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  filter_upwards [(isFiniteMarkovChain_markovChainMeasure swapChain a).occupation_strong_law
    irreducible uniform hπ] with ω h
  refine ⟨h.1 0, fun f ↦ ?_⟩
  have hf := h.2 f
  change Tendsto _ _ (𝓝 (∑ i : Fin 2, (1 / 2 : ℝ) * f i)) at hf
  rw [Fin.sum_univ_two] at hf
  convert hf using 2; ring

end OccupationStrongLawTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.GenerativeModelSampleBound

/-!
# Tests for the generative-model sample bound

A corollary combines row accuracy, action-value accuracy, and both state-value bounds into
one event for two states and two actions, discount `1/2`, and rewards in `[0,3]`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace CSLibExtTest.ComputerScience.GenerativeModelSampleBound

private theorem joint_guarantee :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (M : MDP (Fin 2) (Fin 2) ℝ) (hM : M.Stochastic)
        (_hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 3)
        (n : ℕ) (hn : 0 < n) (X : Fin 2 → Fin 2 → Fin n → Ω → Fin 2)
        (_hX : ∀ s a i, Measurable (X s a i))
        (_hI : ∀ s a, iIndepFun (X s a) μ)
        (_hp : ∀ s a i y, μ.real (X s a i ⁻¹' {y}) = M.prob s a y)
        (_hsize : 16 * c * (2 + Real.log 20) ≤ (n : ℝ)),
        let M' := fun ω => empiricalMDP M (fun s a i => X s a i ω)
        let hM' := fun ω => empiricalMDP_stochastic M (fun s a i => X s a i ω) hn
        (4 / 5 : ℝ) ≤ μ.real {ω |
          (∀ s a, ∑ y, |(M' ω).prob s a y - M.prob s a y| ≤ 1 / 4) ∧
          (∀ s a,
            |qValue (M' ω) (1 / 2) (optimalValue (M' ω) (1 / 2) (hM' ω)
                (by norm_num) (by norm_num)) s a -
              qValue M (1 / 2) (optimalValue M (1 / 2) hM
                (by norm_num) (by norm_num)) s a| ≤ 3 / 2) ∧
          ∀ s,
            optimalValue M (1 / 2) hM (by norm_num) (by norm_num) s ∈ Set.Icc 0 6 ∧
            optimalValue (M' ω) (1 / 2) (hM' ω) (by norm_num) (by norm_num) s ∈ Set.Icc 0 6} := by
  obtain ⟨c, hc, h⟩ := generativeModelSampleBound
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ M hM hr n hn X hX hI hp hsize
  have hs : c * ((Fintype.card (Fin 2) : ℝ) +
      Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2) / (1 / 5))) /
      (1 / 4) ^ 2 ≤ (n : ℝ) := by
    convert hsize using 1
    norm_num
    ring
  have hg := h μ M hM n hn X hX hI hp (1 / 2) (1 / 4) (1 / 5) 3
    (by norm_num) (by norm_num) hr (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hs
  dsimp only at hg ⊢
  norm_num only at hg
  apply hg.1.trans (measureReal_mono ?_)
  intro ω hω
  refine ⟨hω, ?_, ?_⟩
  · intro s a
    simpa only [show (3 : ℝ) * (1 / 2) * (1 / 4) / (1 - 1 / 2) ^ 2 = 3 / 2 by norm_num]
      using hg.2.1 ω hω s a
  · intro s
    simpa only [show (3 : ℝ) / (1 - 1 / 2) = 6 by norm_num] using hg.2.2 ω s

end CSLibExtTest.ComputerScience.GenerativeModelSampleBound

end

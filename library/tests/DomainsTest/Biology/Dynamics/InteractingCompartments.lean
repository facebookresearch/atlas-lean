/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.InteractingCompartments

/-! # Tests for event rates and chain properties in interacting compartments -/

open MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open Domains.Biology.Dynamics.InteractingCompartments

namespace DomainsTest.Biology.Dynamics.InteractingCompartments

variable {d : ℕ} (x : Content d) (M : StochasticCRN (Fin d) Empty)
  (μ : PMF (Content d)) (split : SplitLaw d)

-- All per-compartment and per-pair clocks disappear at zero.
theorem count_empty (κ : Rates) : countRates κ 0 = κ.inflow • Measure.dirac 1 := by
  simp [countRates]

-- An inflow into an empty population creates one compartment, even for zero content.
theorem coarse_empty :
    coarseRates ⟨1, 1, 1, 1⟩ M (PMF.pure x) split 0 = Measure.dirac {x} := by
  simp [coarseRates, orderedRates, PMF.pure_map, PMF.toMeasure_pure]

-- Two compartments with identical contents give a single pair, not zero or two.
theorem merge_equal :
    orderedRates ⟨0, 0, 1, 0⟩ M μ split [x, x] = Measure.dirac [x + x] := by
  simp [orderedRates, StochasticCRN.totalRate, Finset.sum_filter, Fin.sum_univ_two]

-- Either of the two positions can exit, producing the same successor.
theorem exit_equal :
    orderedRates ⟨0, 1, 0, 0⟩ M μ split [x, x] = Measure.dirac [x] + Measure.dirac [x] := by
  simp [orderedRates, StochasticCRN.totalRate, Fin.sum_univ_two]

-- In the absence of compartment events the chemistry clock uses the actual propensity,
-- not the padded holding rate, and relabels just the single content.
theorem chemistry_singleton {ρ : Type*} [Fintype ρ] (A : StochasticCRN (Fin d) ρ) :
    orderedRates ⟨0, 0, 0, 0⟩ A μ split [x] =
      (A.totalRate x).toNNReal • ((A.jumpPMF x).map fun y => [y]).toMeasure := by
  simp [orderedRates]
  rfl

-- Fission can send the full content to just one daughter.
theorem split_one :
    orderedRates ⟨0, 0, 0, 1⟩ M μ (fun y => PMF.pure ⟨(y, 0), add_zero y⟩) [x] =
      Measure.dirac [x, 0] := by
  simp [orderedRates, StochasticCRN.totalRate, PMF.pure_map, PMF.toMeasure_pure]

open MathlibExt.Biology.Dynamics StochasticCRNRegeneration
open MathlibExt.Probability.LogisticBranching

-- With every compartment rate zero, jump times are sums of the unscaled clocks.
theorem count_nonexplosive_zero : Nonexplosive (countRates ⟨0, 0, 0, 0⟩) := by
  intro n
  filter_upwards [JumpHold.ae_tendsto_sum_clock (jumpPMF (countRates ⟨0, 0, 0, 0⟩))] with ω hω
  unfold JumpHold.jumpTime
  simpa [JumpHold.holdingTime, holdRate, countRates] using hω

-- If there is no inflow then the empty population returns at the first padded step.
theorem recurrent_empty_no_inflow (κ : Rates) (h : κ.inflow = 0) :
    RecurrentAt (countRates κ) 0 := by
  filter_upwards [JumpHold.ae_step_mem_support (jumpPMF (countRates κ))] with ω hω
  refine visit_self_one_ne_top_iff.mpr ⟨0, ?_⟩
  simpa [ProbabilityTheory.ctmcJumpChain, jumpPMF, count_empty, h] using hω 0 0

-- The integrability test is exactly the reward for the constant observable one.
theorem positiveRecurrentAt_iff_returnReward (κ : Rates) (n : ℕ) :
    PositiveRecurrentAt (countRates κ) n ↔ RecurrentAt (countRates κ) n ∧
      Integrable (returnReward (holdRate (countRates κ)) (fun _ => 1) n)
        (JumpHold.inputMeasure (jumpPMF (countRates κ))) := by
  unfold PositiveRecurrentAt StochasticCRNErgodicity.IsPositiveRecurrent
    StochasticCRNErgodicity.cycleLength returnReward
  simp [visit_self_zero, jumpTime_zero, reward_one]

-- At stationarity the histogram's size marginal agrees with that of the initial law.
theorem stationary_count_marginal (κ : Rates) (π : PMF (Multiset (Content d)))
    (h : Stationary (coarseRates κ M μ split) π) {t : ℝ} (ht : 0 ≤ t) :
    let Q := coarseRates κ M μ split
    ((law Q π.toMeasure).map (fun ω => path Q ω t)).map Multiset.card =
      π.toMeasure.map Multiset.card := by
  exact congrArg (Measure.map Multiset.card) (h t ht)

end DomainsTest.Biology.Dynamics.InteractingCompartments

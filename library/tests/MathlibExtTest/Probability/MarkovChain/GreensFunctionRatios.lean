/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.GreensFunctionRatios

/-! # Tests for Green's function ratios -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WantedExt.Biology.GreensFunctionRatiosWanted

-- Even when a path starts in the target, both time zero and the first positive hit count.
example {S : Type*} [MeasurableSpace S] (ρ : Measure (ℕ → S)) [IsProbabilityMeasure ρ] :
    stoppedGreen ρ Set.univ Set.univ = 2 := by
  classical
  simp only [stoppedGreen, hittingAfter_univ, Set.mem_univ, and_true]
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => ite_eq_right (by simpa using hn))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

-- If there is no hit, a path contributes a visit at every time.
example {S : Type*} [MeasurableSpace S] (ρ : Measure (ℕ → S)) [IsProbabilityMeasure ρ] :
    stoppedGreen ρ ∅ Set.univ = ⊤ := by
  simp [stoppedGreen]

section

variable (P : Kernel (Bool × Bool) (Bool × Bool)) [IsMarkovKernel P]
  (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ] (T : Set (Bool × Bool))
  (π : Kernel Bool Bool) [IsMarkovKernel π]

local notation "ρ" => MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure P μ

-- At an occupied Boolean coordinate, two-to-one conditional odds give two-to-one Green masses.
example (hT : MeasurableSet T) (hcsd : ∀ᵐ z ∂retainedOccupation ρ T, ∀ n : ℕ,
    0 < ρ (killedCoordinateEvent T n z) →
      (cond ρ (killedCoordinateEvent T n z)).map (fun ω => (ω n).2) = π z)
    (z : Bool) (hz : 0 < retainedOccupation ρ T {z}) (hfin : retainedOccupation ρ T {z} < ⊤)
    (hstep : 0 < P (z, true) {(z, false)}) (hden : 0 < π z {false})
    (hodds : π z {true} = 2 * π z {false}) :
    (stoppedGreen ρ T {(z, true)}).toReal / (stoppedGreen ρ T {(z, false)}).toReal = 2 := by
  have h := greenRatio_eq_conditionalSamplingRatio P μ T hT π hcsd
  rw [ae_iff_of_countable.mp h z hz.ne' true false hstep hz hfin hden, hodds, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  exact mul_div_cancel_right₀ _ (ENNReal.toReal_pos hden.ne' (measure_ne_top _ _)).ne'

end

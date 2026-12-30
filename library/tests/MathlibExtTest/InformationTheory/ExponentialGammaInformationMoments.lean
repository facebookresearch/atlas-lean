/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialGammaInformationMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory ProbabilityTheory MeasureTheory Real Filter

example :
    let P := expMeasure 1
    let Q := gammaMeasure 3 1
    llr P Q =ᵐ[P] (fun x => log 2 - 2 * log x) ∧
      (klDiv P Q).toReal = log 2 + 2 * eulerMascheroniConstant ∧
      variance (llr P Q) P = 2 * π ^ 2 / 3 := by
  intro P Q
  obtain ⟨hll, _, hD, hV⟩ :=
    exponential_gamma_information_moments (a := 3) (by norm_num)
  have hΓ : Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hll] with x hx
    rw [hx, hΓ]
    ring
  · simpa only [hΓ, show (3 : ℝ) - 1 = 2 by norm_num] using hD
  · rw [hV]
    ring

-- Coincident laws (`a = 1`): the log-likelihood ratio vanishes almost surely, the divergence
-- is finite and zero, and the variance vanishes.
example :
    let P := expMeasure 1
    let Q := gammaMeasure 1 1
    llr P Q =ᵐ[P] 0 ∧ klDiv P Q ≠ ⊤ ∧ (klDiv P Q).toReal = 0 ∧ variance (llr P Q) P = 0 := by
  intro P Q
  obtain ⟨hll, hfin, hD, hV⟩ :=
    exponential_gamma_information_moments (a := 1) (by norm_num)
  refine ⟨?_, hfin, ?_, ?_⟩
  · filter_upwards [hll] with x hx
    rw [hx]; simp
  · simpa using hD
  · rw [hV]; ring

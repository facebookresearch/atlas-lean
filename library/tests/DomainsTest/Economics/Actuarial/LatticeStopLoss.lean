/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.LatticeStopLoss
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-! # Tests for the arithmetic-lattice stop-loss recurrence -/

namespace DomainsTest.Economics.Actuarial

open Domains.Economics.Actuarial MathlibExt.Probability.Finance.OptionPayoffs
open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Decision.ExpectedImprovement (expectedImprovement)

-- At unit spacing the recurrence applies to any integrable natural-valued severity,
-- with no bound on its range.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} (hN : Integrable (fun ω ↦ (N ω : ℝ)) μ) (j : ℕ) :
    stopLossTransform μ (fun ω ↦ N ω) (j + 1) =
      stopLossTransform μ (fun ω ↦ N ω) j - μ.real {ω | j < N ω} := by
  have hs : ∀ᵐ ω ∂μ, ∃ n : ℕ, (N ω : ℝ) = n * 1 :=
    .of_forall fun ω ↦ ⟨N ω, (mul_one _).symm⟩
  simpa using stopLossTransform_succ_of_mem_lattice hN zero_lt_one hs j

-- A quarter of the mass is exactly at the lower retention 2; the rest is above 4.
private def severity (high : Bool) : ℝ := if high then 6 else 2

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

local notation "P" => bernoulliMeasure false true quarter

example : stopLossTransform P severity 2 = 3 ∧ (P).real {ω | 2 < severity ω} = 3 / 4 ∧
    stopLossTransform P severity 4 = 3 / 2 := by
  have hlow : stopLossTransform P severity 2 = 3 := by
    norm_num [stopLossTransform, expectedImprovement, integral_bernoulliMeasure,
      europeanCallPayoff, severity, quarter, smul_eq_mul]
  have htail : (P).real {ω | 2 < severity ω} = 3 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem quarter .of_discrete
      (by norm_num [severity]) (by norm_num [severity])]
    norm_num [quarter]
  have hs : ∀ᵐ ω ∂P, ∃ n : ℕ, severity ω = n * 2 := by
    apply Filter.Eventually.of_forall
    intro ω
    cases ω with
    | false => exact ⟨1, by norm_num [severity]⟩
    | true => exact ⟨3, by norm_num [severity]⟩
  have hrec := stopLossTransform_succ_of_mem_lattice (integrable_bernoulliMeasure _ _ _ severity)
    (by norm_num : (0 : ℝ) < 2) hs 1
  norm_num [hlow, htail] at hrec
  exact ⟨hlow, htail, hrec⟩

-- At zero retention, an atom exactly at the upper retention pays the full step.
example {h : ℝ} (hh : 0 < h) : europeanCallPayoff h 0 - europeanCallPayoff h h = h := by
  simpa [hh] using callPayoff_sub_succ_of_mem_lattice (s := h) hh ⟨1, by simp⟩ 0

-- Above both support points the premiums vanish, while at zero the premium is the mean.
example : stopLossTransform P severity 0 = 5 ∧ stopLossTransform P severity 8 = 0 ∧
    stopLossTransform P severity 10 = 0 := by
  norm_num [stopLossTransform, expectedImprovement, integral_bernoulliMeasure, europeanCallPayoff,
    severity, quarter, smul_eq_mul]

-- The identity on ℝ is not everywhere lattice-valued. Concentrating its law at 4 is enough.
example (j : ℕ) : stopLossTransform (Measure.dirac (4 : ℝ)) id ((j + 1 : ℝ) * 2) =
    stopLossTransform (Measure.dirac (4 : ℝ)) id (j * 2) -
      2 * (Measure.dirac (4 : ℝ)).real (Set.Ioi (j * 2)) := by
  apply stopLossTransform_succ_of_mem_lattice (integrable_dirac (by simp)) (by norm_num)
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact ⟨2, by norm_num⟩

-- With loss 3 certain, the spread from 2 to 4 is 1, not twice the strict-tail probability.
example : stopLossTransform (Measure.dirac (3 : ℝ)) id 2 -
    stopLossTransform (Measure.dirac (3 : ℝ)) id 4 ≠
      2 * (Measure.dirac (3 : ℝ)).real (Set.Ioi 2) := by
  norm_num [stopLossTransform, expectedImprovement, europeanCallPayoff, measureReal_def,
    Measure.dirac_apply', measurableSet_Ioi]

end DomainsTest.Economics.Actuarial

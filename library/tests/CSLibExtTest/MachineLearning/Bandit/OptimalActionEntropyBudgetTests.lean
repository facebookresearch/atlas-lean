/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.OptimalActionEntropyBudget
import Mathlib.Tactic

/-!
# Tests for the entropy budget

* When a fair coin decides which of two actions is optimal, the entropy of the optimal action is
  $\log 2$, so the expected information gains of any number of rounds sum to at most $\log 2$,
  whatever the actions and the outcomes.
* When the optimal action is fixed in advance, its entropy is $0$, and so is the sum of the
  expected gains.

No example assumes a hypothesis.
-/

namespace CSLibExtTest.OptimalActionEntropyBudget

open MeasureTheory Real
open scoped ENNReal
open Cslib.MachineLearning.PosteriorInformationRatio

-- A fair coin decides which of two actions is optimal.
private noncomputable def P2 : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure P2 := by
  constructor
  simp only [P2, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- Each action is optimal with probability one half.
private lemma real_P2 (a : Bool) : P2.real (id ⁻¹' {a}) = 1 / 2 := by
  simp only [measureReal_def, P2, smul_apply, add_apply, smul_eq_mul]
  cases a <;> simp [ENNReal.toReal_inv]

/-- When a fair coin decides which of two actions is optimal, the entropy of the optimal action is
$\log 2$. -/
theorem optimalEntropy_P2 : optimalEntropy P2 (id : Bool → Bool) = log 2 := by
  simp only [optimalEntropy, real_P2, Fintype.sum_bool, negMulLog, one_div, log_inv]
  ring

/-- When a fair coin decides which of two actions is optimal, the expected information gains of
any number of rounds sum to at most $\log 2$, for every choice of actions and outcomes. -/
example (A : ℕ → Bool → Bool) (Y : ℕ → Bool → Bool → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, posteriorInfoGain P2 id A Y t ω ∂P2 ≤ log 2 := by
  rw [← optimalEntropy_P2]
  exact sum_integral_posteriorInfoGain_le measurable_id (fun s => measurable_of_finite _)
    (fun s => measurable_of_finite _) T

/-- When the optimal action is fixed in advance, the expected information gains of any number of
rounds sum to $0$. -/
example (A : ℕ → Unit → Bool) (Y : ℕ → Unit → Bool → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∫ ω, posteriorInfoGain (Measure.dirac ()) (fun _ => true) A Y t ω ∂(Measure.dirac ()) =
        0 := by
  have hH : optimalEntropy (Measure.dirac ()) (fun _ : Unit => true) = 0 := by
    simp [optimalEntropy]
  have hle := sum_integral_posteriorInfoGain_le (P := Measure.dirac ())
    (Astar := fun _ : Unit => true) (A := A) (Y := Y) measurable_const
    (fun s => measurable_of_finite _) (fun s => measurable_of_finite _) T
  refine le_antisymm (hH ▸ hle) (Finset.sum_nonneg fun t _ => integral_nonneg_of_ae ?_)
  exact posteriorInfoGain_nonneg _ measurable_const (fun s => measurable_of_finite _)
    (fun s => measurable_of_finite _) t

end CSLibExtTest.OptimalActionEntropyBudget

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.OptimalStopping.PatienceStopping
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Stop after k evaluations without a new best: examples

* Patience `1` under an exchangeable law without ties: the rule stops after exactly `2`
  evaluations with probability `1/2` and after exactly `3` with probability `1/3`.
* Patience `2`: it stops within `5` evaluations with probability `1/3 + 1/4 + 1/5 = 47/60`.
* For independent standard normal evaluations and patience `1`, the rule stops after exactly `2`
  evaluations with probability `1/2`.
* A strictly increasing sequence never stops when `k ≥ 1`; a strictly decreasing one stops after
  exactly `k + 1` evaluations.
-/

namespace MathlibExtTest.PatienceStopping

open MathlibExt.Probability.PatienceStopping MeasureTheory ProbabilityTheory Finset

-- Patience `1`: stop after exactly `2` evaluations with probability `1/2`, after exactly `3` with
-- probability `1/3`.
example {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P] (hP : IsExchangeableWithoutTies P) :
    P.real {x | FirstStop 1 x 2} = 1 / 2 ∧ P.real {x | FirstStop 1 x 3} = 1 / 3 := by
  obtain ⟨h, -⟩ := first_stop_probability hP 1
  exact ⟨by simpa using h 2 (by norm_num) (by norm_num),
    by simpa using h 3 (by norm_num) (by norm_num)⟩

-- Patience `2`: stop within `5` evaluations with probability `47/60`.
example {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P] (hP : IsExchangeableWithoutTies P) :
    P.real {x | ∃ m ≤ 5, StopsAfter 2 x m} = 47 / 60 := by
  have h := (first_stop_probability hP 2).2.2.1
  rw [show 2 * 2 + 1 = 5 by norm_num] at h
  rw [h, show Icc (2 + 1) 5 = {3, 4, 5} by decide]
  norm_num

-- Independent standard normal evaluations, patience `1`: stop after exactly `2` evaluations with
-- probability `1/2`.
example : (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).real {x | FirstStop 1 x 2} = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := (first_stop_probability (iid_exchangeable_without_ties (gaussianReal 0 1)) 1).1 2
    (by norm_num) (by norm_num)
  simpa using h

-- A strictly increasing sequence never stops when `k ≥ 1`.
example {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ} (hx : StrictMono x) (m : ℕ) : ¬StopsAfter k x m := by
  rintro ⟨hkm, hwin⟩
  exact hwin (m - 1) (by omega) (by omega) fun s hs ↦ hx hs

-- A strictly decreasing sequence stops after exactly `k + 1` evaluations.
example (k : ℕ) {x : ℕ → ℝ} (hx : StrictAnti x) : FirstStop k x (k + 1) := by
  refine ⟨⟨le_rfl, fun t ht1 ht2 hnew ↦ ?_⟩, fun m' hm' h ↦ by have := h.1; omega⟩
  have := hnew 0 (by omega)
  have := hx (show 0 < t by omega)
  linarith

end MathlibExtTest.PatienceStopping

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.CanaryExposure
import Mathlib.Tactic.NormNum

/-!
# Tests for the exposure of a canary

* For every $N \ge 1$, a rank uniform on $1, \dots, N$ has mean exposure below $1/\ln 2$.
* For every $N \ge 1$, a rank uniform on $1, \dots, N$ has an exposure of at least $10$ bits with
  probability at most $1/1024$.
* With $N = 4$ candidates, the exposure is at least $1$ bit with probability $1/2$.

Each example assumes, on a probability space, a measurable rank with probability $1/N$ at each of
$1, \dots, N$, $N \ge 1$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.CanaryExposure

open MeasureTheory Finset Real Cslib.MachineLearning.CanaryExposure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For every $N \ge 1$, a uniform rank has mean exposure below $1/\ln 2$. -/
example {N : ℕ} (hN : 1 ≤ N) {R : Ω → ℕ} (hR : Measurable R)
    (hunif : ∀ r ∈ Icc 1 N, P.real (R ⁻¹' {r}) = 1 / N) :
    ∫ ω, exposure N (R ω) ∂P < 1 / log 2 := by
  obtain ⟨-, -, h3, h4⟩ := integral_exposure hN hR hunif
  exact h3.trans_lt h4

/-- For every $N \ge 1$, a uniform rank has an exposure of at least $10$ bits with probability at
most $1/1024$. -/
example {N : ℕ} (hN : 1 ≤ N) {R : Ω → ℕ} (hR : Measurable R)
    (hunif : ∀ r ∈ Icc 1 N, P.real (R ⁻¹' {r}) = 1 / N) :
    P.real {ω | 10 ≤ exposure N (R ω)} ≤ 1 / 1024 := by
  have h := (measureReal_le_exposure hN hR hunif (k := 10) (by norm_num)).2
  rw [show (2 : ℝ) ^ (-(10 : ℝ)) = 1 / 1024 by
    rw [Real.rpow_neg (by norm_num)]; norm_num] at h
  exact h

/-- With $N = 4$ candidates, the exposure is at least $1$ bit with probability $1/2$. -/
example {R : Ω → ℕ} (hR : Measurable R)
    (hunif : ∀ r ∈ Icc 1 4, P.real (R ⁻¹' {r}) = 1 / 4) :
    P.real {ω | 1 ≤ exposure 4 (R ω)} = 1 / 2 := by
  have h := (measureReal_le_exposure (N := 4) (by norm_num) hR (by simpa using hunif)
    (k := 1) (by norm_num)).1
  rw [h, Real.rpow_one]
  norm_num

end CSLibExtTest.MachineLearning.CanaryExposure

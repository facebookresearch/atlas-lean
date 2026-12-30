/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ETC.GapFree

/-!
# Tests for explore-then-commit without knowledge of the gaps

* The charge `Δ exp (-m Δ² / 4)` of one arm reaches its bound `√(2 / (e m))` at `Δ = √(2 / m)`,
  so the bound cannot be lowered.
* With one exploration round per arm, the regret is at most `∑_i Δ_i + (n - k) (k - 1) √(2 / e)`.
* With two arms whose gap is at most `1` and `m = ⌈n^(2/3)⌉`, the regret is at most
  `(1 + √(2 / e)) n^(2/3) + 1`.
-/

namespace CSLibExtTest.MachineLearning.ETC.GapFree

open Real ProbabilityTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.ETC

-- The bound on the charge of one arm is attained at `Δ = √(2 / m)`.
example {m : ℝ} (hm : 0 < m) :
    √(2 / m) * exp (-m * √(2 / m) ^ 2 / 4) = √(2 / (exp 1 * m)) := by
  have hexp : exp (-m * √(2 / m) ^ 2 / 4) = √(exp (-1)) := by
    rw [sq_sqrt (by positivity), ← exp_half]
    congr 1
    field_simp
    ring
  rw [hexp, ← sqrt_mul (by positivity), exp_neg]
  congr 1
  field_simp

-- One exploration round per arm.
example {k : ℕ} [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) {n : ℕ} (hn : k ≤ n) :
    regret ν (etc 1) n ≤ ∑ i, (ν.maxMean - ν.mean i) +
      ((n : ℝ) - k) * (((k : ℝ) - 1) * √(2 / exp 1)) := by
  have h := regret_etc_le_gap_free hν le_rfl (by simpa using hn)
  simpa using h

-- Two arms with gap at most `1`.
example {ν : StochasticBandit 2}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) {n : ℕ}
    (hn : ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ * 2 ≤ n) (hgap : ∀ i, ν.maxMean - ν.mean i ≤ 1) :
    regret ν (etc ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊) n ≤
      (1 + √(2 / exp 1)) * (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
  have h := (regret_etc_ceil_rpow_le hν hn).2 hgap
  have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rwa [h2, mul_one] at h

end CSLibExtTest.MachineLearning.ETC.GapFree

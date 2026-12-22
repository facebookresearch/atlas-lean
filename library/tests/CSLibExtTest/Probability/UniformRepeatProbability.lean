/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.UniformRepeatProbability
import Mathlib.Tactic.NormNum

/-!
# Tests for the uniform repeat-probability bound

Concrete instances of `PMF.iidRepeatProbability_uniform_minimizes_holds` on
`Fin 3` with two samples (bound `2 / 3`, strictly inside `(0, 1)`), covering
each conjunct: the upper bound for an arbitrary law, the exact uniform value,
and the collision lower bound. Boundary regimes: more samples than values
gives probability `0`, and the empty sample gives probability `1`.

Instances of `PMF.iidRepeatProbability_birthday_bounds`: the exponential lower
bound for two samples from any law on `Fin 3`, the constant `0.63` branch of the
second bound (three samples, one value), the uniform upper bound for two samples
from `Fin 5`, and the boundary case of one sample, whose repeat probability the
uniform upper bound forces to `0`.
-/

open scoped ENNReal

namespace CSLibExtTest.Probability.UniformRepeatProbability

example (p : PMF (Fin 3)) :
    p.iidDistinctProbability 2 ≤ ((6 : ℕ) : ℝ≥0∞) / ((3 : ℕ) : ℝ≥0∞) ^ 2 := by
  have h := (PMF.iidRepeatProbability_uniform_minimizes_holds (Fin 3) p 2).1
  simpa [Fintype.card_fin, show Nat.descFactorial 3 2 = 6 from by decide] using h

example : ((PMF.uniformFintype (Fin 3)).iidDistinctProbability 2).toReal = 2 / 3 := by
  have h := (PMF.iidRepeatProbability_uniform_minimizes_holds (Fin 3)
    (PMF.uniformFintype (Fin 3)) 2).2.1
  rw [h, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, Fintype.card_fin,
    show Nat.descFactorial 3 2 = 6 from by decide]
  norm_num

example (p : PMF (Fin 3)) : (1 : ℝ) / 3 ≤ (p.iidRepeatProbability 2).toReal := by
  have h := (PMF.iidRepeatProbability_uniform_minimizes_holds (Fin 3) p 2).2.2
  have hc : Cslib.Crypto.Birthday.collisionProb (Fin 3) 2 = 1 / 3 := by
    rw [Cslib.Crypto.Birthday.collisionProb_eq, Fintype.card_fin,
      show Nat.descFactorial 3 2 = 6 from by decide]
    norm_num
  rw [hc] at h
  exact h

example (p : PMF (Fin 2)) : p.iidDistinctProbability 3 = 0 := by
  have h := (PMF.iidRepeatProbability_uniform_minimizes_holds (Fin 2) p 3).1
  have h0 : ((Fintype.card (Fin 2)).descFactorial 3 : ℝ≥0∞) /
      (Fintype.card (Fin 2) : ℝ≥0∞) ^ 3 = 0 := by
    simp [Fintype.card_fin]
  rw [h0] at h
  exact le_antisymm h zero_le

example (α : Type*) [Fintype α] [Nonempty α] :
    (PMF.uniformFintype α).iidDistinctProbability 0 = 1 := by
  have h := (PMF.iidRepeatProbability_uniform_minimizes_holds α
    (PMF.uniformFintype α) 0).2.1
  simpa using h

-- Two samples from any law on `Fin 3` repeat with probability at least `1 - exp (-1 / 3)`.
example (p : PMF (Fin 3)) : 1 - Real.exp (-(1 / 3)) ≤ (p.iidRepeatProbability 2).toReal := by
  have h := (PMF.iidRepeatProbability_birthday_bounds (Fin 3) p 2).1
  convert h using 4
  norm_num [Fintype.card_fin]

-- The constant branch of the second bound: with three samples and one value,
-- `k (k - 1) / (4 n) = 3 / 2`, so the bound reads `0.63 ≤ 1 - exp (-3)`.
example : (0.63 : ℝ) ≤ 1 - Real.exp (-3) := by
  have h := (PMF.iidRepeatProbability_birthday_bounds (Fin 1)
    (PMF.uniformFintype (Fin 1)) 3).2.1
  norm_num [Fintype.card_fin] at h ⊢
  exact h

-- The uniform upper bound for two samples from `Fin 5` (`2 * 2 < 5`).
example : ((PMF.uniformFintype (Fin 5)).iidRepeatProbability 2).toReal ≤
    1 - Real.exp (-(2 / 5)) := by
  have h := (PMF.iidRepeatProbability_birthday_bounds (Fin 5)
    (PMF.uniformFintype (Fin 5)) 2).2.2 (by simp)
  convert h using 4
  norm_num [Fintype.card_fin]

-- One uniform sample from `Fin 3` never repeats: the uniform upper bound is `0`.
example : ((PMF.uniformFintype (Fin 3)).iidRepeatProbability 1).toReal = 0 := by
  have h := (PMF.iidRepeatProbability_birthday_bounds (Fin 3)
    (PMF.uniformFintype (Fin 3)) 1).2.2 (by simp)
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero] at h
  exact le_antisymm h ENNReal.toReal_nonneg

end CSLibExtTest.Probability.UniformRepeatProbability

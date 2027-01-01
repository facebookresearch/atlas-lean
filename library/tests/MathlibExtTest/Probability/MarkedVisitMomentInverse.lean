/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkedVisitMomentInverse
import Mathlib.Tactic

/-! # Inverting marked-state occupation moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions and first visits, pp. 35–37. Vadhan defines hitting times of finite walks. The marked visit-count moments and their inversion given the stopped balance equations are proved here. -/

open MathlibExt.Probability.MarkedVisitMomentInverse
namespace MarkedVisitMomentInverseTest
-- With no transitions the walk is killed at once: the mark is counted once from itself and never
-- from the other state, so both moments and the hit probability are the same basis vector.
example : let m : Bool → ℝ := Pi.single false 1
    ∀ i, m i = (1 : Matrix Bool Bool ℝ) i false ∧
      m i = (2 * (1 : Matrix Bool Bool ℝ) false false - 1) * m i ∧
      m i = m i / (1 : Matrix Bool Bool ℝ) false false := by
  intro m
  exact (invert 0 1 false (by simp) (by simp) m m m
    (by funext i; cases i <;> simp [m]) (by funext i; cases i <;> simp [m]) (by simp [m])
    (by intro i h; simp [m, h])).1
end MarkedVisitMomentInverseTest

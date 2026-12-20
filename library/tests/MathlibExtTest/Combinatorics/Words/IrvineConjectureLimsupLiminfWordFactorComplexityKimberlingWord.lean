/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.IrvineConjectureLimsupLiminfWordFactorComplexityKimberlingWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the factor complexity of Kimberling's word -/

namespace MathlibExtTest.Combinatorics.Words.IrvineConjectureLimsupLiminfWordFactorComplexityKimberlingWord

open MetaMathlibExt Filter

private theorem sqrt_three_lt_two : √3 < 2 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem one_lt_sqrt_three : 1 < √3 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

-- The upper limit `(30 + √3)/23 ≈ 1.3797` of `ρ(n)/n` is below `7/5`.
example : limsup (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop < 7 / 5 := by
  rw [limsup_liminf_wordFactorComplexity_kimberlingWord.1]
  linarith [sqrt_three_lt_two]

-- The lower limit `(3 + √3)/4 ≈ 1.1830` of `ρ(n)/n` is above `1`.
example : 1 < liminf (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop := by
  rw [limsup_liminf_wordFactorComplexity_kimberlingWord.2]
  linarith [one_lt_sqrt_three]

-- The ratio `ρ(n)/n` does not converge: its lower limit is strictly below its upper limit.
example : liminf (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop <
    limsup (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop := by
  rw [limsup_liminf_wordFactorComplexity_kimberlingWord.1,
    limsup_liminf_wordFactorComplexity_kimberlingWord.2]
  linarith [sqrt_three_lt_two]

end MathlibExtTest.Combinatorics.Words.IrvineConjectureLimsupLiminfWordFactorComplexityKimberlingWord

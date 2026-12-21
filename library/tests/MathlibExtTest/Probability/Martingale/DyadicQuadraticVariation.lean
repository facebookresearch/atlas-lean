/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.DyadicQuadraticVariation

@[expose] public section

open MathlibExt.Probability.Martingale
open scoped BigOperators NNReal

namespace MathlibExtTest.Probability.Martingale.DyadicQuadraticVariation

example {Ω : Type*} (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    dyadicQuadVar (fun _ _ => 0) T n ω = 0 := by
  simp [dyadicQuadVar]

example {Ω : Type*} (ω : Ω) : dyadicQuadVar (fun t _ => (t : ℝ)) 1 0 ω = 1 := by
  unfold dyadicQuadVar
  have hceil : ⌈((1 : ℝ≥0) : ℝ) * 2 ^ (0 : ℕ)⌉₊ = 1 := by norm_num
  rw [hceil, Finset.sum_range_one]
  have hmin : min (1 : ℝ≥0) 0 = 0 := min_eq_right zero_le
  simp only [Nat.cast_zero, zero_add, div_one, pow_zero, min_self, hmin,
    NNReal.coe_one, NNReal.coe_zero, sub_zero, one_pow]

end MathlibExtTest.Probability.Martingale.DyadicQuadraticVariation

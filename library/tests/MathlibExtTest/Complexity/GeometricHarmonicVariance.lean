/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricHarmonicVariance
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let H := fun n : ℕ => ∑ j ∈ range n, 1 / ((j : ℝ)+1)
    let E := fun f : ℕ → ℝ => ∑' n : ℕ, (1-q)*q^n*f n
    q ≤ E (fun n => (H n)^2) - (E H)^2 := by
  intro H E
  rw [(geometric_harmonic_variance q hq).2.1]
  let f := fun j : ℕ => q^(j+1)/((j : ℝ)+1)^2
  have nn j : 0 ≤ f j := div_nonneg (pow_nonneg hq.1.le _) (sq_nonneg _)
  have sum : Summable f := Summable.of_nonneg_of_le nn (fun j => show f j ≤ q^(j+1) from by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (pow_nonneg hq.1.le (j+1))
      (show 0 ≤ ((j:ℝ)+1)^2-1 by nlinarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)])])
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.1.le hq.2))
  simpa [f] using sum.le_tsum 0 (fun j _ => nn j)

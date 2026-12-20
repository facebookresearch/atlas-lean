/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WilsonQuotientBernoulliHarmonic
import Mathlib.Tactic.NormNum

open Finset MathlibExt.NumberTheory.WilsonQuotientsWanted

-- At p = 3 the first two nonzero harmonic terms cancel except for 1/2,
-- agreeing with half of H₁, not half of H₂.
example : (∑ k ∈ range 3, (-1 : ℚ) ^ k * harmonic k) = 1 / 2 := by
  norm_num [sum_range_succ, harmonic_succ]

example : (3 : ℤ) ∣ (wilsonQuotientZPlus 3 - (bernoulli 4 - bernoulli 2 - 1 / 2)).num := by
  have h := prime_dvd_num_wilsonQuotientZPlus_sub_bernoulli_alternating 3 (by decide) (by decide)
  norm_num [sum_range_succ, harmonic_succ] at h ⊢
  exact h

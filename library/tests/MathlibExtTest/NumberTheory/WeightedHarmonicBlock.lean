/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightedHarmonicBlock

open Finset MathlibExt.NumberTheory

example : 2 ∣ (∑ i ∈ Ioc 7 12, (((i+1 : ℕ) : ℚ) / i)).den :=
  two_dvd_weighted_harmonic_block_den 7 12 (by decide) (fun i ↦ i+1) (by simp)

#print axioms two_dvd_weighted_harmonic_block_den

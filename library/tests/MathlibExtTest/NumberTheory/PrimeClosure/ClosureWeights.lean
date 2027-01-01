/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.ClosureWeights

open Finset MathlibExt.NumberTheory.PrimeClosure

example (S : Finset ℕ) (W b n : ℕ) (c : ℝ) :
    missing S c W b n * retained S c W b n = 0 := by
  by_contra he
  obtain ⟨hm, hr⟩ := mul_ne_zero_iff.mp he
  exact (missing_support hm).2 (retained_support hr)

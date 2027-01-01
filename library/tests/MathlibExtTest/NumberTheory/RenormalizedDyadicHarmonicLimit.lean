/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RenormalizedDyadicHarmonicLimit

open MetaMathlibExt

example : ∃ L : ℤ_[2], PadicInt.toZModPow 16 L = 50 := by
  obtain ⟨L, h, -⟩ := dyadic_harmonic_normalized_limit
  exact ⟨L, h⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicProgressionDenominator

open Finset MathlibExt.NumberTheory

example : ¬ ∃ z : ℤ, (∑ i ∈ range 8, (1 : ℚ) / (7 + 2 * i : ℕ)) = z :=
  harmonic_progression_nonintegral (by decide) (by decide) (Or.inr rfl)

#print axioms harmonic_progression_nonintegral

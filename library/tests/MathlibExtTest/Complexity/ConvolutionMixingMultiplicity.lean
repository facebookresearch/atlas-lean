/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConvolutionMixingMultiplicity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (mean : (𝔼 x, f x) = 1) (b : ℝ) (hb : 0 < b)
    (bound : ∀ S : Finset (Fin n), S.Nonempty → |boolFourierCoeff n f S| ≤ b)
    (att : ∃ S : Finset (Fin n), S.Nonempty ∧ |boolFourierCoeff n f S| = b) :
    (𝔼 x, (boolConv f f x - 1)^2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, boolFourierCoeff n f S^4 := by
  simpa using (convolution_mixing_multiplicity f mean b hb bound att).1 1

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.MLSyndromeDecoder
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

-- Even when the parity check has redundant rows, the chosen decoder always returns a codeword.
example {ι ρ : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (p : PMF (ι → ZMod 2)) :
    ∃ T, ∀ y, syndromeDecode H T y ∈ ofParityCheck H := by
  obtain ⟨T, _, h, _⟩ := exists_ml_syndrome_decoder H p
  exact ⟨T, fun y => (h y).1⟩

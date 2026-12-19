/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ProportionalBinaryReedMuller
import CSLibExt.Coding.BinaryReedMullerParameters
import Mathlib.Tactic

/-! # Rounding and exact parameters of binary Reed–Muller codes -/

namespace Cslib.CodingTheory.ProportionalBinaryReedMullerTest

open ProportionalBinaryReedMuller LinearCode Module Finset
open scoped ENat

-- At τ=1/3, five and six variables straddle an order jump. The normalized distance
-- drops from 1/2 to 1/4 although the absolute distance is 16 at both lengths.
example : ⌊(1 / 3 : ℝ) * (5 : ℕ)⌋₊ = 1 ∧ ⌊(1 / 3 : ℝ) * (6 : ℕ)⌋₊ = 2 ∧
    finrank (ZMod 2) (ReedMuller.code (ZMod 2) (Fin 5) 1) = 6 ∧
    (ReedMuller.code (ZMod 2) (Fin 5) 1).minDist = 16 ∧
    finrank (ZMod 2) (ReedMuller.code (ZMod 2) (Fin 6) 2) = 22 ∧
    (ReedMuller.code (ZMod 2) (Fin 6) 2).minDist = 16 := by
  refine ⟨(Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num),
    (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num), ?_, ?_, ?_, ?_⟩
  · rw [(ReedMuller.binary_parameters 5 1 (by norm_num)).2.2.1]; decide
  · rw [(ReedMuller.binary_parameters 5 1 (by norm_num)).2.2.2]; rfl
  · rw [(ReedMuller.binary_parameters 6 2 (by norm_num)).2.2.1]; decide
  · rw [(ReedMuller.binary_parameters 6 2 (by norm_num)).2.2.2]; rfl

-- The exponent theorem applies at τ = 1/3.
example := proportional_exponents (τ := 1 / 3) (by norm_num) (by norm_num)

end Cslib.CodingTheory.ProportionalBinaryReedMullerTest

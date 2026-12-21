/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallPrimitiveResidues
import Mathlib.Tactic.NormNum.NatSqrt

#print axioms ZMod.exists_small_signed_multiple

-- Neither coordinate is invertible, but 2 and 3 generate the unit ideal modulo 6.
example : ∃ (m : ZMod 6) (r s : ℤ), m ≠ 0 ∧ (m*2 ≠ 0 ∨ m*3 ≠ 0) ∧
    r.natAbs ≤ 2 ∧ s.natAbs ≤ 2 ∧ (r : ZMod 6) = m*2 ∧ (s : ZMod 6) = m*3 := by
  simpa only [show Nat.sqrt 6 = 2 by norm_num] using
    ZMod.exists_small_signed_multiple (n := 6) (by decide) 2 3 ⟨-1,1,by decide⟩

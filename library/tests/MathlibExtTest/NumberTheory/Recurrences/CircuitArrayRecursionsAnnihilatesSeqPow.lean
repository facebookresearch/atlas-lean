/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsAnnihilatesSeqPow

/-!
# Checks for `X - C c` annihilating the powers of `c`

Over `ℚ`, `X - C 2` annihilates `s ↦ 2 ^ s`; in particular its operator sum vanishes at `s = 3`.
-/

namespace MetaMathlibExt

open Polynomial

/-- `X - C 2` annihilates the powers of `2` over `ℚ`. -/
example : AnnihilatesSeq (X - C (2 : ℚ)) (fun s => 2 ^ s) :=
  annihilatesSeq_X_sub_C_pow 2

/-- At `s = 3` the operator sum of `X - C 2` applied to `s ↦ 2 ^ s` is zero. -/
example : (X - C (2 : ℚ)).sum (fun i a => a * 2 ^ (3 + i)) = 0 :=
  annihilatesSeq_X_sub_C_pow (2 : ℚ) 3

end MetaMathlibExt

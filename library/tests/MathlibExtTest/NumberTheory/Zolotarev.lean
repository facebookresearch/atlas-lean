/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Zolotarev
import Mathlib.Tactic.NormNum.LegendreSymbol

open Equiv.Perm

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Modulo seven, multiplication by 4 is even; multiplication by 5 is odd.
example : (sign (Units.mulLeft (Units.mk0 (4 : ZMod 7) (by decide))) : ℤ) = 1 := by
  simpa using (legendreSym.sign_mulLeft (p := 7) (by decide) 4 (by decide)).trans
    (by norm_num : legendreSym 7 4 = 1)

example : (sign (Units.mulLeft (Units.mk0 (5 : ZMod 7) (by decide))) : ℤ) = -1 := by
  simpa using (legendreSym.sign_mulLeft (p := 7) (by decide) 5 (by decide)).trans
    (by norm_num : legendreSym 7 5 = -1)

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.UniversalIncompatibility
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum

/-! # Small universal tree sets, including the exception and a rounded-up odd case -/

open WantedExt.Biology.UniversalTreeSetWanted

example : universalIncompatibility 2 = 1 := by
  rw [universalIncompatibility_eq.1 2 1 (by decide) (by decide), Nat.ceil_eq_iff (by decide)]
  norm_num [Nat.choose]

example : universalIncompatibility 3 = 1 := universalIncompatibility_eq.2

example : universalIncompatibility 4 = 3 := by
  rw [universalIncompatibility_eq.1 4 2 (by decide) (by decide), Nat.ceil_eq_iff (by decide)]
  norm_num [Nat.choose]

example : universalIncompatibility 5 = 5 := by
  rw [universalIncompatibility_eq.1 5 2 (by decide) (by decide), Nat.ceil_eq_iff (by decide)]
  norm_num [Nat.choose]

example : universalIncompatibility 6 = 10 := by
  rw [universalIncompatibility_eq.1 6 3 (by decide) (by decide), Nat.ceil_eq_iff (by decide)]
  norm_num [Nat.choose]

example : universalIncompatibility 7 = 18 := by
  rw [universalIncompatibility_eq.1 7 3 (by decide) (by decide), Nat.ceil_eq_iff (by decide)]
  norm_num [Nat.choose]

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedWeightDirectionalInfluence
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open scoped symmDiff

example {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (h : Fintype.card I=8) :
    ∃ A B : Finset I, A.card+B.card=5 ∧ (A ∆ B).card=3 := by
  apply (exists_card_add_card_card_symmDiff_iff (I := I) 5 3 (by omega)).1.mpr
  norm_num [h]

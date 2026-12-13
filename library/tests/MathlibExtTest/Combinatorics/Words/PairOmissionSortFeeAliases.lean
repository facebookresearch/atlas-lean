/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PairOmissionSortFeeAliases
public meta import MathlibExt.Combinatorics.Words.PairOmissionSortFeeAliases

import Mathlib.Tactic
open OmissionSort Finset
private def extreme (i : Fin 4) := (i.val+3)%4
example : bill extreme {1,2}=1 := by
  rw [bill,show (univ : Finset (Fin 4)) \ {1,2}={0,3} by decide]
  simp only [sum_pair (by decide : (0:Fin 4) ≠ 3)]
  norm_num [extreme,Fin.lt_def]
example : bill extreme {0,2}=0 := by
  rw [bill,show (univ : Finset (Fin 4)) \ {0,2}={1,3} by decide]
  simp only [sum_pair (by decide : (1:Fin 4) ≠ 3)]
  norm_num [extreme,Fin.lt_def]

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeTraceRepairFanoutTightBlocks
public meta import CSLibExt.Computability.Machines.TapeTraceRepairFanoutTightBlocks

import Mathlib.Tactic
open TraceFanout Finset

private def ref (i : Bool) : ℤ := if i then 2 else 0
private def cap (i j : Bool) := ref j - ref i

example : fits (fun _ => Set.univ) (fun _ _ => True) cap ref := by
  constructor
  · simp
  · intro i j _; simp [cap]

example : ¬up (fun _ => Set.univ) (fun _ _ => True) cap 1 ref (fun i => ref i+1) := by
  rintro ⟨_,_,S,_,small,h⟩
  have all i : i ∈ S := by
    by_contra no
    have impossible : ref i + 1 = ref i := (h i).2 no
    omega
  have eq : S = univ := eq_univ_of_forall all
  rw [eq] at small; norm_num at small

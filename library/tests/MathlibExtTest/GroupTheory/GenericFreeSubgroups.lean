/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GenericFreeSubgroups

open MathlibExt.GroupTheory.GenericFreeSubgroupsKourovka11Problem75Wanted

example : (fun _ : Fin 1 => (1 : FreeGroup (Fin 2))) ∈ presentations 2 1 0 := by
  simp [presentations]

example : (fun _ : Fin 1 => (1 : FreeGroup (Fin 2))) ∉ presentations 2 1 1 := by
  simp [presentations]

example : Filter.Tendsto
    (fun d => (({r ∈ presentations 2 1 d |
        ∀ s : Finset (PresentedGroup (Set.range r)), s.card < 2 →
          IsFreeGroup (Subgroup.closure (s : Set (PresentedGroup (Set.range r))))} : Set _).ncard : ℝ) /
      (presentations 2 1 d).ncard)
    Filter.atTop (nhds 1) :=
  fewerGeneratorSubgroupsFreeGeneric_holds 2 1 le_rfl le_rfl

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.WireLogic

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

example : ¬ Wired 1 0 [] := by
  rintro ⟨_, _, h⟩
  exact Bool.false_ne_true ((h 0 (by decide)).1.symm.trans (h 0 (by decide)).2.1)

example : Wired 1 1 [false, true] := by
  refine ⟨fun _ => false, fun _ j => decide (0 < j), fun i hi => ?_⟩
  have : i = 0 := by omega
  subst i
  refine ⟨rfl, rfl, fun j hj => ?_⟩
  have : j = 0 := by omega
  subst j
  rfl

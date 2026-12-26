/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.Construction

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

private def exampleShop : Shop := ⟨2, 1, [(0, 1)]⟩

example : MultiprocessorTaskOpenShopChainsTardinessFeasible exampleShop.instanceOf := by
  let a : Fin exampleShop.n := ⟨0, by decide⟩
  apply Shop.feasible_of_compatible (S := {a}) (Finset.card_singleton a)
  intro r _
  rw [Finset.sum_singleton]
  exact exampleShop.weight_le _ _

example (d : Shop) (hk : d.k = 0) :
    MultiprocessorTaskOpenShopChainsTardinessFeasible d.instanceOf := by
  apply Shop.feasible_of_compatible (S := ∅) (by simp [hk])
  intro r _
  simp

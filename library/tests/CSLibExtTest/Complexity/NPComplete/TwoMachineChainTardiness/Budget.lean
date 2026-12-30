/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.Budget

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

private def single : Shop := ⟨2, 1, [(0, 1)]⟩

example : single.price 0 = 0 := by decide

example : single.budget = single.price 1 := by
  rw [← single.sum_price (by decide)]
  change ∑ i ∈ Finset.range 2, single.price i = _
  simp [Finset.sum_range_succ, show single.price 0 = 0 by decide]

example (d : Shop) (v : Fin d.n) (h : d.k < d.n) :
    d.cost (fun _ j => d.k * d.len + j) v = d.price d.k :=
  Shop.serial_cost v le_rfl h (fun _ => rfl)

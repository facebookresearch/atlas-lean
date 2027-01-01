/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.EqualChains

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

private def oneEdge : Shop := ⟨3, 2, [(0, 1)]⟩

example : oneEdge.weight 0 0 = 1 ∧ oneEdge.weight 2 0 = 0 := by decide

example : oneEdge.mark 0 0 = oneEdge.mark 2 0 + 1 := by decide

example : oneEdge.date 1 (oneEdge.mark 1 0) = oneEdge.limit 0 :=
  oneEdge.date_mark 1 (by decide)

example : (oneEdge.len - 1, oneEdge.len) ∉ oneEdge.arcs := by
  rw [Shop.mem_arcs]
  decide

example : WellFormed (Shop.mk 0 0 []).instanceOf := Shop.wellFormed _

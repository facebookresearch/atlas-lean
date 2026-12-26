/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.LateOrder

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

example (d : Shop) (hk : d.k ≤ d.n)
    (hn : ∀ S : Finset (Fin d.n), S.card = d.k → ¬ d.Compatible S) :
    ¬ MultiprocessorTaskOpenShopChainsTardinessFeasible d.instanceOf := by
  intro h
  obtain ⟨S, hc, hi⟩ := Shop.compatible_of_feasible hk h
  exact hn S hc hi

example : ¬ (Shop.mk 2 2 [(0, 1)]).Compatible Finset.univ := by
  intro h
  have := h 0 (by decide)
  exact (by decide : ¬ ∑ v : Fin 2, (Shop.mk 2 2 [(0, 1)]).weight v 0 ≤ 1) this

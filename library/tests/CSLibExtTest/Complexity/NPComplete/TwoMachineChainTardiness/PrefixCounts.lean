/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.PrefixCounts

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

example (d : Shop) (s : d.Starts) (h : d.Valid s) (T : ℕ)
    (ht : ∀ v, ∀ j < d.len, s v j < T) : d.n * d.len ≤ T := by
  simpa using h.capacity Finset.univ (fun _ => d.len) T
    (fun _ _ => le_rfl) (fun v _ => ht v)

example : MultiprocessorTaskOpenShopChainsTardinessFeasible (Shop.mk 0 0 []).instanceOf := by
  rw [Shop.feasible_iff]
  refine ⟨fun _ _ => 0, ⟨?_, ?_⟩, ?_⟩
  · intro v
    exact Fin.elim0 v
  · intro v
    exact Fin.elim0 v
  · simp

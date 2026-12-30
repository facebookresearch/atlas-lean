/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Slots

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : ∃ e : Fin 2 → Fin 2, Function.Injective e := by
  have h : Fits 2 (fun _ : Fin 2 => 3) := by
    intro t
    exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨e, he⟩ := h.labels
  exact ⟨e, fun {i j} => he i j rfl⟩

example : ¬ Schedulable 1 [1] [(0, 0)] 10 := by
  rintro ⟨u, _, hp, _⟩
  exact lt_irrefl _ (hp ⟨0, by decide⟩ ⟨0, by decide⟩ (List.mem_cons_self))

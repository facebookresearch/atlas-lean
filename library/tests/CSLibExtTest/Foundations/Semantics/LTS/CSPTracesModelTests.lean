/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Foundations.Semantics.LTS.CSPTracesModel

namespace Cslib.LTS

variable {State Event : Type*} (lts : LTS State (Option (Option Event))) (p q : State)

example : (OrderDual.ofDual (lts.cspTracesModel p)).val = (lts.cspObservations p).1.1 := rfl

example : lts.cspTracesModel p ≤ lts.cspTracesModel q ↔
    (lts.cspObservations q).1.1 ⊆ (lts.cspObservations p).1.1 := Iff.rfl

example : lts.cspTracesModel p = lts.cspTracesModel q ↔
    lts.cspTracesModel p ≤ lts.cspTracesModel q ∧
      lts.cspTracesModel q ≤ lts.cspTracesModel p :=
  ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun h ↦ le_antisymm h.1 h.2⟩

example : [] ∈ (OrderDual.ofDual (lts.cspTracesModel p)).val :=
  mem_csp_traces_iff.mpr ⟨⟨[], Or.inl rfl⟩, p, SMTr.refl lts p⟩

example (a : Event) : [none, some a] ∉ (OrderDual.ofDual (lts.cspTracesModel p)).val := by
  intro h
  obtain ⟨⟨u, hu | hu⟩, _⟩ := mem_csp_traces_iff.mp h
  all_goals cases u <;> simp at hu

end Cslib.LTS

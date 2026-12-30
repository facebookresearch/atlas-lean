/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Placement

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- Even when the two ends of a logical edge have different kinds,
-- the first internal node has distinct ports in the same tile.
example {E : Type} (D : Drawing E) (e : E) :
    let x : D.circuit.Port := (⟨e, ⟨0, by have := (D.circuit.wire e).range; omega⟩⟩, true)
    D.site (D.circuit.turn x) = D.site x ∧ D.facing (D.circuit.turn x) ≠ D.facing x := by
  intro x
  refine ⟨D.site_turn x, fun he => ?_⟩
  have h := D.site_inj (D.site_turn x) he
  obtain ⟨a, -, -, ne⟩ := D.circuit.internal e 0 (by have := (D.circuit.wire e).range; omega)
  exact ne (h.symm.trans a)

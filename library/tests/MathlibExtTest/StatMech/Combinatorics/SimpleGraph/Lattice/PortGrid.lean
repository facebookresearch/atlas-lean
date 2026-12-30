/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortGrid

/-! # Coordinate tests for port grids -/

open StatMech.Lattice

-- Even a mark with no incident wire has a unique location in the rectangle.
example (x : Site 2) : ∃ g : PortGrid ℕ, g.Valid (fun _ t => t = []) {x} [none, none, none] 1 ∧
    ∃ i, i < 3 ∧ g.mark i 0 = some x := by
  have p : PortRows (fun _ t => t = ([] : List ℕ)) {x} [none, none, none] 1 :=
    .site [] [] none none none none (by simp) rfl (.empty 3 0)
  obtain ⟨g, h⟩ := p.realize
  obtain ⟨i, j, he⟩ := (h.labels x).mp (by simp)
  have hb : ¬ (3 ≤ i ∨ 1 ≤ j) := fun hh => by
    have := (h.outside i j hh).2.2
    simp [he] at this
  exact ⟨g, h, i, by omega, by rwa [show j = 0 by omega] at he⟩

-- A single incidence cannot occur at an unmarked point.
example {I : Site 2 → List ℕ → Prop} : ¬ PortCell I none (some 0) none none none := by
  simp [PortCell]

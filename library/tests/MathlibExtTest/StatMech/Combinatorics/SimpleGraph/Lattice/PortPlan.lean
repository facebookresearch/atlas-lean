/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortPlan

/-! # Tests for boundary port reduction -/

open StatMech.Lattice

-- Nested pairs close from the inside, without visiting a new site.
example {I : Site 2 → List ℕ → Prop} : PortPlan I ∅ [3, 8, 8, 3] :=
  .close [3] [3] 8 (.close [] [] 3 .done)

-- A single edge joins two different sites with one incidence at each.
example {x y : Site 2} (h : x ≠ y) :
    PortPlan (fun _ t => t = [1]) {x, y} [] :=
  .start (by simpa using h) (t := [1]) (by decide) rfl
    (.visit [] [] 1 (t := []) (by simp) (by decide) rfl .done)

-- Sites carrying no edge may be marked and visited in separate components.
example (M : Finset (Site 2)) : PortPlan (IncidentPorts (fun _ => (none : Option ℕ))) M [] := by
  apply portPlan_of_lattice M (by exact fun _ h => h) (by simp) (by simp)
  rintro x _ a t ⟨l, _, _, hl⟩
  simp at hl

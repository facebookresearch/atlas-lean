/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortRows

/-! # Tests for grid routing of ordered ports -/

open StatMech.Lattice

-- Closing a pair with an empty column between its ports takes a shift and a cap.
example {I : Site 2 → List ℕ → Prop} : PortRows I ∅ [some 7, none, some 7] 2 :=
  PortRows.gap_right [some 7] [some 7] [] (.cap [] [none] 7 (.empty 3 0))

-- Shift both wires one column to the right before joining them.
example {I : Site 2 → List ℕ → Prop} : PortRows I ∅ [some 4, some 4, none] 3 :=
  PortRows.gap_left [] [some 4, some 4] [] (.cap [none] [] 4 (.empty 3 0))

-- Four ports at the first site are allowed; two nested pairs complete the plan.
example (x : Site 2) : PortRows (fun _ t => t = [1, 2, 2, 1]) {x} (List.replicate 10 none)
    324 := by
  have h : PortPlan (fun _ t => t = [1, 2, 2, 1]) {x} [] :=
    .start (t := [1, 2, 2, 1]) (by simp) (by decide) rfl
      (.close [1] [1] 2 (.close [] [] 1 .done))
  simpa using h.rows 10 (by simp)

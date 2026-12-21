/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EvenLengthPath.Internal.Construction

/-! Tests for `CSLibExt.Complexity.NPComplete.EvenLengthPath.Internal.Construction`. -/

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath.Internal

open Cslib.Complexity.Karp

-- Degenerate and small inputs produce well-formed `EvenLengthPathInstance` values.
example : WellFormed (evenInstance 0 []) ∧
    WellFormed (evenInstance 1 []) ∧
    WellFormed (evenInstance 3 [(0, 1)]) :=
  ⟨evenInstance_wellFormed 0 [], evenInstance_wellFormed 1 [],
    evenInstance_wellFormed 3 [(0, 1)]⟩

-- `vid` is injective across distinct tags and coordinates.
example : vid .W 0 0 ≠ vid .Z 0 0 ∧ vid .X 0 0 ≠ vid .Y 0 0 := by
  constructor <;> intro h <;> cases (vid_inj h).1

-- Backward soundness rules out an even-length simple path for the non-3-colorable graph `K₄`.
example : ¬ EvenLengthPathFeasible
    (evenInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  intro hfeas
  have hn : 0 < 4 := by decide
  have hm : 0 < [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].length := by decide
  have hbnd : ∀ e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
      e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 := by decide
  obtain ⟨c, hc⟩ := colProper_of_feasible hn hm hbnd hfeas
  have h01 : c 0 ≠ c 1 := hc (0, 1) (by decide)
  have h02 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h03 : c 0 ≠ c 3 := hc (0, 3) (by decide)
  have h12 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h13 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h23 : c 2 ≠ c 3 := hc (2, 3) (by decide)
  omega

end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath.Internal

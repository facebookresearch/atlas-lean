/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Tests for the collapse of the polynomial hierarchy

The collapse gives polynomial-time deciders for the second level and complements of
third-level languages. A language in `PH` outside `P` separates `P` from `NP`.
-/

public section

namespace CSLibExtTest.Complexity.KeyTheorems.PHCollapse

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

example (h : P = NP) : SigmaK 2 ⊆ P := by
  intro L hL
  rw [← ph_collapses h]
  exact Set.mem_iUnion.mpr ⟨2, hL⟩

example (h : P = NP) (L : DecisionProblem) (hL : L ∈ SigmaK 3) : Lᶜ ∈ P := by
  apply compl_mem_P
  rw [← ph_collapses h]
  exact Set.mem_iUnion.mpr ⟨3, hL⟩

example (hL : ∃ L : DecisionProblem, L ∈ PH ∧ L ∉ P) : P ≠ NP := by
  intro h
  obtain ⟨L, hPH, hP⟩ := hL
  exact hP ((ph_collapses h) ▸ hPH)

end CSLibExtTest.Complexity.KeyTheorems.PHCollapse

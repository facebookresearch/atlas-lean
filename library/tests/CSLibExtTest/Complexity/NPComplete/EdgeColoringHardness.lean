/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EdgeColoringHardness

/-! # Tests for SAT reducibility to EDGE COLORING -/

open MetaMathlibExt.Complexity.NPComplete.EdgeColoring
open Cslib.CookLevin (satDec)

example : Cslib.Complexity.PolyManyOneRed satDec edgeColoringDec :=
  satDec_polyManyOneRed_edgeColoring

example {x y : List Bool} (hx : satDec x = true) (hy : satDec y = false) :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      edgeColoringDec (f x) = true ∧ edgeColoringDec (f y) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_edgeColoring
  exact ⟨f, hf, (h x).symm.trans hx, (h y).symm.trans hy⟩

#print axioms satDec_polyManyOneRed_edgeColoring

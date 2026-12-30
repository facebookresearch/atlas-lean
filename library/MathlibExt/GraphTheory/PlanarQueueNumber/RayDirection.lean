/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.SegmentMotion
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-! # A single ray direction avoiding finitely many forbidden lines -/

namespace PlanarQueueNumber.Geometry

/-- **A direction avoiding finitely many slopes.** A finite family of nonzero directions all make
a nonzero determinant with one direction of the form $(1,s)$. The family can include both edge
directions and vectors from query points to vertices. -/
public theorem exists_avoiding_slope {I : Type*} [Finite I] (w : I → ℝ × ℝ)
    (hw : ∀ i, w i ≠ (0, 0)) : ∃ s : ℝ, ∀ i, (w i).2 ≠ s * (w i).1 := by
  obtain ⟨b, hb⟩ := Finite.bddAbove_range fun i => (w i).2 / (w i).1
  refine ⟨b + 1, fun i hi => ?_⟩
  by_cases hx : (w i).1 = 0
  · exact hw i (Prod.ext hx (by simpa [hx] using hi))
  · have hle := hb (Set.mem_range_self i)
    have heq : (w i).2 / (w i).1 = b + 1 := (div_eq_iff hx).mpr hi
    linarith

end PlanarQueueNumber.Geometry

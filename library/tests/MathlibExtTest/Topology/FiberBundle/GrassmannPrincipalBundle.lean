/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.FiberBundle.GrassmannPrincipalBundle
import Mathlib.Tactic

noncomputable section
open Topology GrassmannFrame ContinuousMap
variable {k n : ℕ}
local notation "Frames " a:arg b:arg =>
  {v : Fin a → EuclideanSpace ℝ (Fin b) // Orthonormal ℝ v}

-- Actual bundle coordinates are the inner products with the section columns.
example (u v : Frames k n) (h : plane v ∈ patch u) (i j : Fin k) :
    ((trivialization u) v).2.val i j = inner ℝ ((localFrame u ⟨plane v, h⟩).val i) (v.val j) := by
  have e : (chart u ⟨v, h⟩).1 = ⟨plane v, h⟩ := Subtype.ext (chart_fst ..)
  rw [trivialization_apply u v h]; simpa only [e] using chart_coordinates u ⟨v, h⟩ i j

end

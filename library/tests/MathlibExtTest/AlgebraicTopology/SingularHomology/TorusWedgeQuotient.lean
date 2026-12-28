/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.TorusWedgeQuotient
import Mathlib.Tactic

noncomputable section
open Set Topology Metric TorusWedge
local notation "T" => UnitAddCircle × UnitAddCircle
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- Changing the chosen pole really sends the old pole to the new one; it is not
-- an unmarked equivalence of the targets.
example (s t : S) : ∃ (q r : C(T, S)) (e : S ≃ₜ S), IsQuotientMap q ∧ IsQuotientMap r ∧
    (∀ z, e (q z) = r z) ∧ e s = t := by
  obtain ⟨q, hq, a, b⟩ := exists_collapse s
  obtain ⟨r, hr, c, d⟩ := exists_collapse t
  obtain ⟨e, h, _⟩ := identification q r hq hr b d
  have hz : ((0, 0) : T) ∈ CyclicWedgeCover.base (0 : UnitAddCircle) := Or.inl rfl
  exact ⟨q, r, e, hq, hr, h, (congrArg e ((a _).mpr hz)).symm.trans
    ((h _).trans ((c _).mpr hz))⟩

-- Any two sphere-to-torus maps agreeing at the mark are homotopic relative to it.
example (s : S) (r g : C(S, T)) (h : r s = g s) : r.HomotopicRel g {s} := by
  have hr := reverse_null r s; rw [h] at hr
  exact hr.trans (reverse_null g s).symm

end

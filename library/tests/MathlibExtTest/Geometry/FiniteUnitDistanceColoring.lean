/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FiniteUnitDistanceColoring
import MathlibExt.Geometry.PlaneUnitDistanceSevenColor

namespace EuclideanGeometry

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- The existing seven-coloring restricts to every finite point set, with all its unit edges.
example (S : Set Plane) (hS : S.Finite) :
    ∃ c : S → Fin 7, ∀ x y : S, dist x.val y.val = 1 → c x ≠ c y :=
  (unitDistanceColorable_iff_forall_finite 7).mp exists_seven_coloring S hS

-- The contrapositive gives a single finite obstruction, not a different set for each coloring.
example (k : ℕ+) (h : ¬ ∃ c : Plane → Fin k, ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ S : Set Plane, S.Finite ∧ ¬ ∃ c : S → Fin k, ∀ x y : S, dist x.val y.val = 1 → c x ≠ c y := by
  classical
  obtain ⟨S, hS⟩ := Classical.not_forall.mp (mt (unitDistanceColorable_iff_forall_finite k).mpr h)
  exact ⟨S, Classical.not_imp.mp hS⟩

end EuclideanGeometry

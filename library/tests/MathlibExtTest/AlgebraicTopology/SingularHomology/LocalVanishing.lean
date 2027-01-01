/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.LocalVanishing

/-! # Integral local homology in degrees other than the dimension -/

open AlgebraicTopology CategoryTheory Limits Set

private noncomputable abbrev atPoint {X : Type} [TopologicalSpace X] (x : X) (i : ℤ) :=
  (relativeSingularHomologyIntFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) i).obj
    (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X))

-- Each point has a singleton chart, even though the ambient space has two points.
example : IsZero (atPoint (1 : Fin 2) 1) := by
  refine isZero_integralLocalHomology_of_ne (TopCat.of (Fin 2)) 0 ?_ 1 1 (by decide)
  intro x
  exact ⟨{x}, isOpen_discrete _, mem_singleton x, ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩

-- Degree zero, a higher degree, and a negative degree at the origin of the plane.
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem planeCharts (x : Plane) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Plane) :=
  ⟨univ, isOpen_univ, mem_univ x, ⟨Homeomorph.Set.univ _⟩⟩

example : IsZero (atPoint (0 : Plane) 0) :=
  isZero_integralLocalHomology_of_ne (TopCat.of Plane) 2 planeCharts 0 0 (by decide)

example : IsZero (atPoint (0 : Plane) 3) :=
  isZero_integralLocalHomology_of_ne (TopCat.of Plane) 2 planeCharts 0 3 (by decide)

example : IsZero (atPoint (0 : Plane) (-1)) :=
  isZero_integralLocalHomology_of_ne (TopCat.of Plane) 2 planeCharts 0 (-1) (by decide)

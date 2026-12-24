/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.FiniteMarkedSurfaces
import Mathlib.Tactic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology MarkedHomology
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev R (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} Z n
private abbrev P {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

open Metric
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "𝕋" => UnitAddCircle × UnitAddCircle

-- The mark-free zero group is ℤ; a single mark kills it without changing degree two.
example : (R 0).obj (P (∅ : Set S)) ≅ Z := sphere_groups ∅ 0 ≪≫ eqToIso (by simp)
example (x : 𝕋) : IsZero ((R 0).obj (P ({x} : Set 𝕋))) :=
  (isZero_zero _).of_iso (torus_groups {x} 0 ≪≫ eqToIso (by simp))
example (x : 𝕋) : ∀ v : (R 2).obj (P ({x} : Set 𝕋)), ∃! u : singularHomologyℤ 2 (TopCat.of 𝕋),
    singularHomologyPairQuotientMap AddCommGrpCat Z (P ({x} : Set 𝕋)) 2 u = v := by
  have e := absolute_high ({x} : Set 𝕋) 0
  let f := singularHomologyPairQuotientMap AddCommGrpCat Z (P ({x} : Set 𝕋)) 2
  have bij := ConcreteCategory.bijective_of_isIso f
  intro v; obtain ⟨u, hu⟩ := bij.surjective v
  exact ⟨u, hu, fun w hw ↦ bij.injective (hw.trans hu.symm)⟩

end

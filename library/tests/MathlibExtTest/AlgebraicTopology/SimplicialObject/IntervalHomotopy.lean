/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialObject.IntervalHomotopy

/-!
# Tests for simplicial homotopies indexed by the simplices of the interval
-/

open CategoryTheory SimplexCategory
open scoped Simplicial

-- The contraction keeps the vertices before the jump and sends the others to the last vertex.
example : (toLast (𝟙 ⦋2⦌) (const ⦋2⦌ ⦋1⦌ 0)).toOrderHom 0 = 0 := by decide
example : (toLast (𝟙 ⦋2⦌) (const ⦋2⦌ ⦋1⦌ 1)).toOrderHom 0 = 2 := by decide
example : (toLast (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).toOrderHom 0 = 0 := by decide
example : (toLast (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).toOrderHom 1 = 1 := by decide

universe u

-- The constant homotopy of the identity, and the quasi-isomorphism it gives.
example {A : Type*} [Category A] [Abelian A] (X : SimplicialObject A) :
    QuasiIso ((AlgebraicTopology.normalizedMooreComplex A).map (𝟙 X)) :=
  SimplicialObject.IntervalHomotopy.quasiIso_normalizedMooreComplex_map (𝟙 X) (𝟙 X)
    (Category.comp_id _)
    { map := fun n _ => 𝟙 _
      naturality := fun θ _ => by rw [Category.comp_id, Category.id_comp]
      map_zero := fun _ => rfl
      map_one := fun n => by rw [Category.comp_id]; rfl }

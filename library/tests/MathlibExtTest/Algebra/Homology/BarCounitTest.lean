/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.BarCounitTest
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The second bar counit after extending scalars

For ring maps `k → A → B` of commutative rings, apply the unbounded bar comparison
to `G = A ⊗ₖ -` and `H = B ⊗ₐ -`. No flatness of `B` over `A` is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.BarTotal

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  (f : k →+* A) (g : A →+* B) (X : CochainComplex (ModuleCat A) ℤ)

local instance extendAdditive {R S : Type u} [CommRing R] [CommRing S] (p : R →+* S) :
    (ModuleCat.extendScalars.{u,u,u} p).Additive :=
  preservesFiniteColimits_le_additiveFunctor _ _ _ (by
    rw [ObjectProperty.preservesFiniteColimits_iff]
    infer_instance)

example : QuasiIso (((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (augmentation (bar X (ModuleCat.extendRestrictScalarsAdj f).counit)
      (ModuleCat.extendRestrictScalarsAdj f).counit)) := by
  let T := (ModuleCat.extendRestrictScalarsAdj f).toComonad
  exact quasiIso_second X _ _ T.δ T.left_counit T.right_counit

example (i : ℤ) (m n : ℕ) :
    let e := (ModuleCat.extendRestrictScalarsAdj f).counit
    let T := (ModuleCat.extendRestrictScalarsAdj f).toComonad
    let H := ModuleCat.extendScalars.{u,u,u} g
    let G := ModuleCat.restrictScalars.{u,u,u} f ⋙ ModuleCat.extendScalars f
    ∃ a : H.obj (block G X (m + 1) n (i + 1)) ⟶
        H.obj (block G X m (n + 1) (i + 1)),
      H.map (cell X e (m + 1) n (i + 1)) ≫ H.map (error X e T.δ i) =
        a ≫ H.map (cell X e m (n + 1) (i + 1)) := by
  intro e T H G
  obtain ⟨a, ha⟩ := lower_error X e T.δ T.left_counit T.right_counit m n i
  exact ⟨H.map a, by rw [← H.map_comp, ha, H.map_comp]⟩

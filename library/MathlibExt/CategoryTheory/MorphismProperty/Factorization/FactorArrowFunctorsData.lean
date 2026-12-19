/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Original complete factor Arrow functors from given data

The left factor keeps the original source, and the right factor keeps the
original target. Both use the supplied middle object on arrows and the
supplied middle map on commutative squares. No factorization choice is made.
-/

@[expose] public section

set_option autoImplicit false

universe uC vC

open CategoryTheory

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type uC} [Category.{vC} C] {W₁ W₂ : MorphismProperty C}

/-- Send `a` to `Arrow.mk (data.i.app a)` and `φ` to the square with components `φ.left` and
`data.Z.map φ`. -/
def originalLeftFactorFunctor (data : FunctorialFactorizationData W₁ W₂) :
    Arrow C ⥤ Arrow C where
  obj a := Arrow.mk (data.i.app a)
  map φ := Arrow.homMk φ.left (data.Z.map φ) (data.i.naturality φ)
  map_id a := by
    apply Arrow.hom_ext
    · rfl
    · exact data.Z.map_id a
  map_comp φ ψ := by
    apply Arrow.hom_ext
    · rfl
    · exact data.Z.map_comp φ ψ

/-- Send `a` to `Arrow.mk (data.p.app a)` and `φ` to the square with components `data.Z.map φ` and
`φ.right`. -/
def originalRightFactorFunctor (data : FunctorialFactorizationData W₁ W₂) :
    Arrow C ⥤ Arrow C where
  obj a := Arrow.mk (data.p.app a)
  map φ := Arrow.homMk (data.Z.map φ) φ.right (data.p.naturality φ)
  map_id a := by
    apply Arrow.hom_ext
    · exact data.Z.map_id a
    · rfl
  map_comp φ ψ := by
    apply Arrow.hom_ext
    · exact data.Z.map_comp φ ψ
    · rfl

/-- The left and right components of `data.originalLeftFactorFunctor.map φ` are `φ.left` and
`data.Z.map φ`. -/
theorem originalLeftFactorFunctor_map_fields
    (data : FunctorialFactorizationData W₁ W₂) {a b : Arrow C} (φ : a ⟶ b) :
    (data.originalLeftFactorFunctor.map φ).left = φ.left ∧
      (data.originalLeftFactorFunctor.map φ).right = data.Z.map φ := ⟨rfl, rfl⟩

/-- The left and right components of `data.originalRightFactorFunctor.map φ` are `data.Z.map φ`
and `φ.right`. -/
theorem originalRightFactorFunctor_map_fields
    (data : FunctorialFactorizationData W₁ W₂) {a b : Arrow C} (φ : a ⟶ b) :
    (data.originalRightFactorFunctor.map φ).left = data.Z.map φ ∧
      (data.originalRightFactorFunctor.map φ).right = φ.right := ⟨rfl, rfl⟩

end CategoryTheory.MorphismProperty.FunctorialFactorizationData

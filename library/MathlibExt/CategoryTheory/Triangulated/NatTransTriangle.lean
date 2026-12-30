/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Natural transformations on mapped triangles

For categories with integer shifts, a natural transformation between functors
commuting with shifts gives a morphism between their images of every triangle,
provided the transformation commutes with the shifts. Its three components
are the original components of the transformation. The third square uses the
shift-compatibility equation and naturality of the original third arrow.

For triangulated functors, invertibility at the first and third vertices of
a distinguished triangle implies invertibility at the middle vertex. This
allows finite-filtration arguments to retain the literal transformation maps.
-/

@[expose] public noncomputable section

namespace CategoryTheory.NatTrans

open Pretriangulated

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ]
  {F G H : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]

/-- A shift-compatible natural transformation acts on every mapped triangle
through its three original component maps. -/
@[simps]
def mapTriangle (τ : F ⟶ G) [τ.CommShift ℤ] : F.mapTriangle ⟶ G.mapTriangle where
  app T :=
    { hom₁ := τ.app T.obj₁
      hom₂ := τ.app T.obj₂
      hom₃ := τ.app T.obj₃
      comm₁ := τ.naturality T.mor₁
      comm₂ := τ.naturality T.mor₂
      comm₃ := by
        change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
            (τ.app T.obj₁)⟦(1 : ℤ)⟧' =
          τ.app T.obj₃ ≫ (G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁)
        calc
          _ = F.map T.mor₃ ≫ ((F.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫
              (τ.app T.obj₁)⟦(1 : ℤ)⟧') := Category.assoc _ _ _
          _ = F.map T.mor₃ ≫ (τ.app (T.obj₁⟦(1 : ℤ)⟧) ≫
              (G.commShiftIso (1 : ℤ)).hom.app T.obj₁) :=
            congrArg (fun a : F.obj (T.obj₁⟦(1 : ℤ)⟧) ⟶ (G.obj T.obj₁)⟦(1 : ℤ)⟧ =>
              F.map T.mor₃ ≫ a) (NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁)
          _ = (F.map T.mor₃ ≫ τ.app (T.obj₁⟦(1 : ℤ)⟧)) ≫
              (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ := (Category.assoc _ _ _).symm
          _ = (τ.app T.obj₃ ≫ G.map T.mor₃) ≫
              (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ :=
            congrArg (fun a : F.obj T.obj₃ ⟶ G.obj (T.obj₁⟦(1 : ℤ)⟧) =>
              a ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁) (τ.naturality T.mor₃)
          _ = _ := Category.assoc _ _ _ }
  naturality {T T'} φ := by
    apply TriangleMorphism.ext
    · exact τ.naturality φ.hom₁
    · exact τ.naturality φ.hom₂
    · exact τ.naturality φ.hom₃

@[simp]
theorem mapTriangle_id (F : C ⥤ D) [F.CommShift ℤ] :
    (𝟙 F : NatTrans F F).mapTriangle = 𝟙 F.mapTriangle := by
  apply NatTrans.ext
  funext T
  apply TriangleMorphism.ext <;> rfl

@[simp]
theorem mapTriangle_comp (τ : F ⟶ G) (σ : G ⟶ H) [τ.CommShift ℤ] [σ.CommShift ℤ] :
    (τ ≫ σ).mapTriangle = τ.mapTriangle ≫ σ.mapTriangle := by
  apply NatTrans.ext
  funext T
  apply TriangleMorphism.ext <;> rfl

section Distinguished

variable [Limits.HasZeroObject C] [Limits.HasZeroObject D] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  [F.IsTriangulated] [G.IsTriangulated]

/-- A shift-compatible transformation between triangulated functors is invertible
at the middle vertex whenever it is invertible at the two other vertices. -/
theorem isIso_app_middle_of_distinguished (τ : F ⟶ G) [τ.CommShift ℤ]
    (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : IsIso (τ.app T.obj₁)) (h₃ : IsIso (τ.app T.obj₃)) :
    IsIso (τ.app T.obj₂) :=
  Pretriangulated.isIso₂_of_isIso₁₃ (τ.mapTriangle.app T)
    (F.map_distinguished T hT) (G.map_distinguished T hT) h₁ h₃

end Distinguished

end CategoryTheory.NatTrans

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Connecting maps and coefficient/source naturality

For an abelian category with a derived category, a short exact sequence has a
connecting map from its final single object to its first single object
shifted by +1. A sequence morphism and a natural transformation between
additive exact functors give the corresponding square of connecting maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

omit [HasDerivedCategory.{tD} D] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/-- **Source and coefficient transport commute on short complexes.**
For φ: S → T and τ: F → G, mapping φ by F and then applying τ at T equals
applying τ at S and then mapping φ by G. This is componentwise naturality
of τ.
-/
theorem exactSourceCoefficientInterchange (φ : S ⟶ T) (τ : F ⟶ G) :
    F.mapShortComplex.map φ ≫ T.mapNatTrans τ =
      S.mapNatTrans τ ≫ G.mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact τ.naturality φ.τ₁
  · exact τ.naturality φ.τ₂
  · exact τ.naturality φ.τ₃

/-- **Connecting maps are natural in a sequence morphism and exact coefficients.**
For φ: S → T and τ: F → G, put aᵢ = F(φᵢ) ≫ τ at Tᵢ. Then
δ of F(S), followed by single(a₁) shifted by +1, equals single(a₃) followed
by δ of G(T).
-/
theorem singleDelta_joint_exact_naturality (φ : S ⟶ T) (τ : F ⟶ G) :
    (hS.map_of_exact F).singleδ ≫
        ((DerivedCategory.singleFunctor D 0).map (F.map φ.τ₁ ≫ τ.app T.X₁))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor D 0).map (F.map φ.τ₃ ≫ τ.app T.X₃) ≫
        (hT.map_of_exact G).singleδ := by
  let θ : S.map F ⟶ T.map G := F.mapShortComplex.map φ ≫ T.mapNatTrans τ
  simpa only [ShortComplex.ShortExact.singleTriangle.map_hom₁,
    ShortComplex.ShortExact.singleTriangle.map_hom₃, θ, Functor.mapShortComplex,
    ShortComplex.mapNatTrans, ShortComplex.Hom.comp] using
      (ShortComplex.ShortExact.singleTriangle.map (hS.map_of_exact F)
        (hT.map_of_exact G) θ).comm₃

/-- **The connecting-map square also has its coefficient-first formula.**
Use bᵢ = τ at Sᵢ ≫ G(φᵢ). Naturality of τ identifies this formula with the
source-first connecting-map square.
-/
theorem singleDelta_joint_exact_naturality_coefficient_first (φ : S ⟶ T) (τ : F ⟶ G) :
    (hS.map_of_exact F).singleδ ≫
        ((DerivedCategory.singleFunctor D 0).map (τ.app S.X₁ ≫ G.map φ.τ₁))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor D 0).map (τ.app S.X₃ ≫ G.map φ.τ₃) ≫
        (hT.map_of_exact G).singleδ := by
  rw [← τ.naturality φ.τ₁, ← τ.naturality φ.τ₃]
  exact singleDelta_joint_exact_naturality hS hT φ τ

/-- **Connecting maps commute with a natural transformation of exact functors.**
The two endpoint components are τ at S₁ and S₃; the first is shifted by +1.
-/
theorem singleDelta_exact_coefficient_naturality (τ : F ⟶ G) :
    (hS.map_of_exact F).singleδ ≫ ((DerivedCategory.singleFunctor D 0).map (τ.app S.X₁))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor D 0).map (τ.app S.X₃) ≫ (hS.map_of_exact G).singleδ := by
  simpa only [ShortComplex.ShortExact.singleTriangle.map_hom₁,
    ShortComplex.ShortExact.singleTriangle.map_hom₃, ShortComplex.mapNatTrans] using
    (ShortComplex.ShortExact.singleTriangle.map (hS.map_of_exact F)
      (hS.map_of_exact G) (S.mapNatTrans τ)).comm₃

/-- **Connecting maps commute with a morphism of short exact sequences.**
The endpoint maps are F(φ₁) and F(φ₃), with the first shifted by +1.
-/
theorem singleDelta_exact_source_naturality (φ : S ⟶ T) :
    (hS.map_of_exact F).singleδ ≫ ((DerivedCategory.singleFunctor D 0).map (F.map φ.τ₁))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor D 0).map (F.map φ.τ₃) ≫ (hT.map_of_exact F).singleδ := by
  simpa only [NatTrans.id_app, Category.comp_id] using
    singleDelta_joint_exact_naturality hS hT φ (𝟙 F)

end CategoryTheory.ShortComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coefficient functors and actual product comparisons

An additive coefficient functor has a canonical map from the image of a
product sequence to the product of the image sequences. This is the native
product comparison on each of the three terms. It commutes with the original
sequence maps, maps of coefficient sequences and natural transformations of
coefficient functors.

Exactness of a coefficient functor and exactness of products earn the two
short exact sequences independently. They do not imply that the comparison
is invertible. The comparison becomes an isomorphism only when the functor
also preserves the specified products. In particular, flat tensor factors
alone are not asserted to commute with an infinite product totalization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE w

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type w} [HasProducts.{w} C] [HasProducts.{w} D]
    (F : C ⥤ D) [F.Additive]

/-- Native product comparison commutes with the original component coefficient maps. -/
theorem coefficientPiComparison_map {X Y : I → C} (f : ∀ i, X i ⟶ Y i) :
    F.map (Limits.Pi.map f) ≫ piComparison F Y =
      piComparison F X ≫ Limits.Pi.map (fun i => F.map (f i)) := by
  apply Limits.Pi.hom_ext
  intro i
  simp only [Category.assoc, piComparison_comp_π, piComparison_comp_π_assoc,
    Limits.Pi.map_π, ← Functor.map_comp]

/-- The three native product comparisons form an actual map of coefficient short complexes. -/
def coefficientPiComparison (S : I → ShortComplex C) :
    (coefficientPi S).map F ⟶ coefficientPi (fun i => (S i).map F) where
  τ₁ := piComparison F (fun i => (S i).X₁)
  τ₂ := piComparison F (fun i => (S i).X₂)
  τ₃ := piComparison F (fun i => (S i).X₃)
  comm₁₂ := (coefficientPiComparison_map F (fun i => (S i).f)).symm
  comm₂₃ := (coefficientPiComparison_map F (fun i => (S i).g)).symm

/-- The comparison has the prescribed original projection on the injection term. -/
@[reassoc]
theorem coefficientPiComparison_τ₁_π (S : I → ShortComplex C) (i : I) :
    (coefficientPiComparison F S).τ₁ ≫ Limits.Pi.π (fun j => F.obj (S j).X₁) i =
      F.map (Limits.Pi.π (fun j => (S j).X₁) i) := piComparison_comp_π _ _ _

/-- The comparison has the prescribed original projection on the middle term. -/
@[reassoc]
theorem coefficientPiComparison_τ₂_π (S : I → ShortComplex C) (i : I) :
    (coefficientPiComparison F S).τ₂ ≫ Limits.Pi.π (fun j => F.obj (S j).X₂) i =
      F.map (Limits.Pi.π (fun j => (S j).X₂) i) := piComparison_comp_π _ _ _

/-- The comparison has the prescribed original projection on the quotient term. -/
@[reassoc]
theorem coefficientPiComparison_τ₃_π (S : I → ShortComplex C) (i : I) :
    (coefficientPiComparison F S).τ₃ ≫ Limits.Pi.π (fun j => F.obj (S j).X₃) i =
      F.map (Limits.Pi.π (fun j => (S j).X₃) i) := piComparison_comp_π _ _ _

/-- Original maps of coefficient sequences commute with the same fixed product comparison. -/
theorem coefficientPiComparison_naturality {S T : I → ShortComplex C}
    (φ : ∀ i, S i ⟶ T i) :
    F.mapShortComplex.map (coefficientPiMap φ) ≫ coefficientPiComparison F T =
      coefficientPiComparison F S ≫
        coefficientPiMap (fun i => F.mapShortComplex.map (φ i)) := by
  apply ShortComplex.hom_ext
  · exact coefficientPiComparison_map F (fun i => (φ i).τ₁)
  · exact coefficientPiComparison_map F (fun i => (φ i).τ₂)
  · exact coefficientPiComparison_map F (fun i => (φ i).τ₃)

/-- Preserving the actual product shape, separately from exactness, earns a sequence isomorphism. -/
def coefficientPiComparisonIso (S : I → ShortComplex C)
    [PreservesLimitsOfShape (Discrete I) F] :
    (coefficientPi S).map F ≅ coefficientPi (fun i => (S i).map F) := by
  let X₁ : I → C := fun i => (S i).X₁
  let X₂ : I → C := fun i => (S i).X₂
  let X₃ : I → C := fun i => (S i).X₃
  let e (X : I → C) : F.obj (∏ᶜ X) ≅ ∏ᶜ fun i => F.obj (X i) := by
    letI : PreservesLimit (Discrete.functor X) F :=
      (‹PreservesLimitsOfShape (Discrete I) F›).preservesLimit
    exact PreservesProduct.iso F X
  have hHom (X : I → C) : (e X).hom = piComparison F X := by
    letI : PreservesLimit (Discrete.functor X) F :=
      (‹PreservesLimitsOfShape (Discrete I) F›).preservesLimit
    exact PreservesProduct.iso_hom F X
  have h₁₂ : (e X₁).hom ≫ Limits.Pi.map (fun i : I => F.map (S i).f) =
      F.map (Limits.Pi.map (fun i : I => (S i).f)) ≫ (e X₂).hom := by
    rw [hHom X₁, hHom X₂]
    exact (coefficientPiComparison_map F (fun i : I => (S i).f)).symm
  have h₂₃ : (e X₂).hom ≫ Limits.Pi.map (fun i : I => F.map (S i).g) =
      F.map (Limits.Pi.map (fun i : I => (S i).g)) ≫ (e X₃).hom := by
    rw [hHom X₂, hHom X₃]
    exact (coefficientPiComparison_map F (fun i : I => (S i).g)).symm
  exact ShortComplex.isoMk (e X₁) (e X₂) (e X₃) h₁₂ h₂₃

/-- The earned isomorphism has precisely the native comparison as its forward map. -/
@[simp]
theorem coefficientPiComparisonIso_hom (S : I → ShortComplex C)
    [PreservesLimitsOfShape (Discrete I) F] :
    (coefficientPiComparisonIso F S).hom = coefficientPiComparison F S := by
  apply ShortComplex.hom_ext
  · let X : I → C := fun i => (S i).X₁
    letI : PreservesLimit (Discrete.functor X) F :=
      (‹PreservesLimitsOfShape (Discrete I) F›).preservesLimit
    change (PreservesProduct.iso F X).hom = piComparison F X
    exact PreservesProduct.iso_hom F X
  · let X : I → C := fun i => (S i).X₂
    letI : PreservesLimit (Discrete.functor X) F :=
      (‹PreservesLimitsOfShape (Discrete I) F›).preservesLimit
    change (PreservesProduct.iso F X).hom = piComparison F X
    exact PreservesProduct.iso_hom F X
  · let X : I → C := fun i => (S i).X₃
    letI : PreservesLimit (Discrete.functor X) F :=
      (‹PreservesLimitsOfShape (Discrete I) F›).preservesLimit
    change (PreservesProduct.iso F X).hom = piComparison F X
    exact PreservesProduct.iso_hom F X

/-- The inverse comparison retains the actual coefficient projection after applying the functor. -/
@[reassoc]
theorem coefficientPiComparisonIso_inv_τ₃_π (S : I → ShortComplex C)
    [PreservesLimitsOfShape (Discrete I) F] (i : I) :
    (coefficientPiComparisonIso F S).inv.τ₃ ≫
        F.map (Limits.Pi.π (fun j => (S j).X₃) i) =
      Limits.Pi.π (fun j => F.obj (S j).X₃) i := by
  let X : I → C := fun j => (S j).X₃
  letI : PreservesLimit (Discrete.functor X) F :=
    (‹PreservesLimitsOfShape (Discrete I) F›).preservesLimit
  let e : F.obj (∏ᶜ X) ≅ ∏ᶜ fun j => F.obj (X j) := PreservesProduct.iso F X
  change e.inv ≫ F.map (Limits.Pi.π X i) = Limits.Pi.π (fun j => F.obj (X j)) i
  apply (Iso.inv_comp_eq e).2
  have hHom : e.hom = piComparison F X := PreservesProduct.iso_hom F X
  rw [hHom]
  exact (piComparison_comp_π F X i).symm

/-- Exact coefficient functors and exact products earn the product of the image sequences. -/
theorem coefficientPi_image_shortExact (S : I → ShortComplex C)
    (hS : ∀ i, (S i).ShortExact)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasExactLimitsOfShape (Discrete I) D] :
    (coefficientPi (fun i => (S i).map F)).ShortExact :=
  coefficientPi_shortExact (fun i => (S i).map F) (fun i => (hS i).map_of_exact F)

/-- The image of the product sequence is short exact under exactness on the source products. -/
theorem coefficientPi_mapped_shortExact (S : I → ShortComplex C)
    (hS : ∀ i, (S i).ShortExact)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasExactLimitsOfShape (Discrete I) C] :
    ((coefficientPi S).map F).ShortExact :=
  (coefficientPi_shortExact S hS).map_of_exact F

section Transformation

variable {F} (G : C ⥤ D) [G.Additive] (θ : F ⟶ G)

/-- Coefficient-functor naturality commutes with the comparison on every actual product term. -/
theorem coefficientPiComparison_functor_naturality (X : I → C) :
    θ.app (∏ᶜ X) ≫ piComparison G X =
      piComparison F X ≫ Limits.Pi.map (fun i => θ.app (X i)) := by
  apply Limits.Pi.hom_ext
  intro i
  simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π,
    piComparison_comp_π_assoc]
  exact (θ.naturality (Limits.Pi.π X i)).symm

/-- A change of coefficient functor gives a literal commuting square of product sequence maps. -/
theorem coefficientPiComparison_changeFunctor (S : I → ShortComplex C) :
    (coefficientPi S).mapNatTrans θ ≫ coefficientPiComparison G S =
      coefficientPiComparison F S ≫
        coefficientPiMap (fun i => (S i).mapNatTrans θ) := by
  apply ShortComplex.hom_ext
  · exact coefficientPiComparison_functor_naturality G θ (fun i => (S i).X₁)
  · exact coefficientPiComparison_functor_naturality G θ (fun i => (S i).X₂)
  · exact coefficientPiComparison_functor_naturality G θ (fun i => (S i).X₃)

/-- A coefficient-sequence map and a coefficient-functor change commute on all three product terms. -/
theorem coefficientPi_changeFunctor_sequence_naturality {S T : I → ShortComplex C}
    (φ : ∀ i, S i ⟶ T i) :
    coefficientPiMap (fun i => F.mapShortComplex.map (φ i)) ≫
        coefficientPiMap (fun i => (T i).mapNatTrans θ) =
      coefficientPiMap (fun i => (S i).mapNatTrans θ) ≫
        coefficientPiMap (fun i => G.mapShortComplex.map (φ i)) := by
  rw [coefficientPiMap_comp, coefficientPiMap_comp]
  congr 1
  funext i
  apply ShortComplex.hom_ext
  · exact θ.naturality (φ i).τ₁
  · exact θ.naturality (φ i).τ₂
  · exact θ.naturality (φ i).τ₃

end Transformation

section Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E] [HasProducts.{w} E]
    (G : D ⥤ E) [G.Additive]

/-- Iterated coefficient functors use the composite of the same native product comparisons. -/
theorem coefficientPiComparison_functor_comp (X : I → C) :
    piComparison (F ⋙ G) X =
      G.map (piComparison F X) ≫ piComparison G (fun i => F.obj (X i)) := by
  apply Limits.Pi.hom_ext
  intro i
  let Y : I → D := fun j => F.obj (X j)
  let Z : I → E := fun j => (F ⋙ G).obj (X j)
  let q : (∏ᶜ Z) ⟶ Z i := Limits.Pi.π Z i
  have hLeft : piComparison (F ⋙ G) X ≫ q = G.map (F.map (Limits.Pi.π X i)) :=
    piComparison_comp_π (F ⋙ G) X i
  have hRight : piComparison G Y ≫ q = G.map (Limits.Pi.π Y i) :=
    piComparison_comp_π G Y i
  have hInner : piComparison F X ≫ Limits.Pi.π Y i = F.map (Limits.Pi.π X i) :=
    piComparison_comp_π F X i
  have hMap : G.map (piComparison F X ≫ Limits.Pi.π Y i) =
      G.map (piComparison F X) ≫ G.map (Limits.Pi.π Y i) :=
    G.map_comp (piComparison F X) (Limits.Pi.π Y i)
  change piComparison (F ⋙ G) X ≫ q = (G.map (piComparison F X) ≫ piComparison G Y) ≫ q
  rw [hLeft, Category.assoc, hRight, ← hMap, hInner]

/-- The actual three-term comparison for iterated coefficients retains its composite maps. -/
theorem coefficientPiComparison_comp (S : I → ShortComplex C) :
    coefficientPiComparison (F ⋙ G) S =
      G.mapShortComplex.map (coefficientPiComparison F S) ≫
        coefficientPiComparison G (fun i => (S i).map F) := by
  apply ShortComplex.hom_ext
  · exact coefficientPiComparison_functor_comp F G (fun i => (S i).X₁)
  · exact coefficientPiComparison_functor_comp F G (fun i => (S i).X₂)
  · exact coefficientPiComparison_functor_comp F G (fun i => (S i).X₃)

end Composition

end CategoryTheory.ShortComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedLowerEdgeModels
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeLowerEdgeConeCriteria
public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitude
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Canonical derived maps from the upper bound on their original mapping cone

This file gives finite-dimension criteria for maps on canonical total-derived
cohomology via their K-injective computing models.

The hypothesis bounds the cone of the original map. No bound on a chosen model,
expected computing isomorphism, or triangulated structure on the total-derived
functor is an input.
-/

@[expose] public noncomputable section

namespace CochainComplex.LowerEdge

open CategoryTheory Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A native mapping-cone term is injective when the two original terms are injective. -/
theorem injective_mappingCone_X
    (I J : CochainComplex C ℤ) (m : I ⟶ J)
    [∀ k : ℤ, Injective (I.X k)] [∀ k : ℤ, Injective (J.X k)] (n : ℤ) :
    Injective ((CochainComplex.mappingCone m).X n) := by
  let e : (CochainComplex.mappingCone m).X n ≅ I.X (n + 1) ⊞ J.X n :=
    HomologicalComplex.homotopyCofiber.XIsoBiprod m n (n + 1) (by
      change n + 1 = n + 1
      rfl)
  exact Injective.of_iso e.symm (by infer_instance)

end CochainComplex.LowerEdge

namespace CategoryTheory.Functor

open Limits

universe uC vC uD vD wC wD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

set_option quotPrecheck false in
local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The ordinary dimension bound computes the mapped model cone in every degree
above the retained original cone ceiling. -/
theorem mapped_modelCone_upper_isZero
    {d : ℕ} (hF : ∀ (X : C) (p : ℕ), d < p → IsZero ((F.rightDerived p).obj X))
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) (r : L ⟶ J) (hr : QuasiIso r)
    [∀ k : ℤ, Injective (I.X k)] [∀ k : ℤ, Injective (J.X k)]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r)
    (a : ℤ) (hcone : ∀ k : ℤ, a < k →
      IsZero ((CochainComplex.mappingCone f).homology k))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero ((CochainComplex.mappingCone
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m)).homology n) := by
  let ψ : CochainComplex.mappingCone f ⟶ CochainComplex.mappingCone m :=
    CochainComplex.mappingCone.map f m q r hm.symm
  letI : QuasiIso ψ :=
    CochainComplex.LowerEdge.quasiIso_mappingCone_map f m q r hm.symm hq hr
  letI : ∀ k : ℤ, Injective ((CochainComplex.mappingCone m).X k) :=
    fun k => CochainComplex.LowerEdge.injective_mappingCone_X I J m k
  have hmodel : ∀ k : ℤ, a < k →
      IsZero ((CochainComplex.mappingCone m).homology k) := by
    intro k hk
    let e := asIso (HomologicalComplex.homologyMap ψ k)
    exact (hcone k hk).of_iso e.symm
  have hI : (CochainComplex.mappingCone m).IsLE a :=
    (CochainComplex.isLE_iff (CochainComplex.mappingCone m) a).2 (by
      intro k hk
      exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hmodel k hk))
  have hV : FunctorFamily.VanishesAbove F.rightDerived d :=
    fun p hp X => hF X p hp
  have hFI : CochainComplex.IsLE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone m))
      (a + (d : ℤ)) :=
    F.isLE_mapHomologicalComplex_of_injective d hV (CochainComplex.mappingCone m) a hI
  have hz : IsZero
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone m)).homology n) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (((CochainComplex.isLE_iff _ (a + (d : ℤ))).1 hFI) n hn)
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso m F
  exact hz.of_iso (H.mapIso e).symm

/-- An original cone upper bound earns invertibility of the canonical total-derived
homology map through an actual supplied square of computing models. -/
theorem isIso_totalRightDerivedHomologyMap_of_models_mappingCone_upper
    {d : ℕ} (hF : ∀ (X : C) (p : ℕ), d < p → IsZero ((F.rightDerived p).obj X))
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective]
    (r : L ⟶ J) (hr : QuasiIso r) [J.IsKInjective]
    [∀ k : ℤ, Injective (I.X k)] [∀ k : ℤ, Injective (J.X k)]
    (f : K ⟶ L) (m : I ⟶ J) (hm : q ≫ m = f ≫ r)
    (a : ℤ) (hcone : ∀ k : ℤ, a < k →
      IsZero ((CochainComplex.mappingCone f).homology k))
    (n : ℤ) (hn : a + (d : ℤ) + 1 < n) :
    IsIso ((DerivedCategory.homologyFunctor D n).map
      ((RF).map (DerivedCategory.Q.map f))) := by
  have hprev := F.mapped_modelCone_upper_isZero hF K I L J q hq r hr f m hm
    a hcone (n - 1) (by omega)
  have hcurr := F.mapped_modelCone_upper_isZero hF K I L J q hq r hr f m hm
    a hcone n (by omega)
  letI : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n) :=
    CochainComplex.LowerEdge.isIso_homologyMap_of_adjacent_mappingCone_isZero
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n hprev hcurr
  have hchart :
      (DerivedCategory.homologyFunctor D n).map
          ((RF).map (DerivedCategory.Q.map f)) =
        (F.totalRightDerivedHomologyIsoOfKInjectiveModel K I q hq n).hom ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m) n ≫
          (F.totalRightDerivedHomologyIsoOfKInjectiveModel L J r hr n).inv := by
    exact F.totalRightDerivedHomologyMap_eq_model_conjugate
      K I L J q hq r hr f m hm n
  rw [hchart]
  infer_instance

/-- The actual functorial K-injective resolution discharges both model choices and
lifts the original cochain map, retaining its original cone upper bound. -/
theorem isIso_totalRightDerivedHomologyMap_of_mappingCone_upper
    {d : ℕ} (hF : ∀ (X : C) (p : ℕ), d < p → IsZero ((F.rightDerived p).obj X))
    (K L : CochainComplex C ℤ) (f : K ⟶ L)
    (a : ℤ) (hcone : ∀ k : ℤ, a < k →
      IsZero ((CochainComplex.mappingCone f).homology k))
    (n : ℤ) (hn : a + (d : ℤ) + 1 < n) :
    IsIso ((DerivedCategory.homologyFunctor D n).map
      ((RF).map (DerivedCategory.Q.map f))) := by
  let I : CochainComplex C ℤ := (CochainComplex.kInjectiveResolutionFunctor C).obj K
  let J : CochainComplex C ℤ := (CochainComplex.kInjectiveResolutionFunctor C).obj L
  let q : K ⟶ I := (CochainComplex.kInjectiveResolutionInclusion C).app K
  let r : L ⟶ J := (CochainComplex.kInjectiveResolutionInclusion C).app L
  let m : I ⟶ J := (CochainComplex.kInjectiveResolutionFunctor C).map f
  letI : I.IsKInjective := by
    change ((CochainComplex.kInjectiveResolutionFunctor C).obj K).IsKInjective
    infer_instance
  letI : J.IsKInjective := by
    change ((CochainComplex.kInjectiveResolutionFunctor C).obj L).IsKInjective
    infer_instance
  letI : ∀ k : ℤ, Injective (I.X k) := by
    intro k
    change Injective (((CochainComplex.kInjectiveResolutionFunctor C).obj K).X k)
    infer_instance
  letI : ∀ k : ℤ, Injective (J.X k) := by
    intro k
    change Injective (((CochainComplex.kInjectiveResolutionFunctor C).obj L).X k)
    infer_instance
  have hq : QuasiIso q := by
    change QuasiIso ((CochainComplex.kInjectiveResolutionInclusion C).app K)
    infer_instance
  have hr : QuasiIso r := by
    change QuasiIso ((CochainComplex.kInjectiveResolutionInclusion C).app L)
    infer_instance
  have hm : q ≫ m = f ≫ r :=
    ((CochainComplex.kInjectiveResolutionInclusion C).naturality f).symm
  exact F.isIso_totalRightDerivedHomologyMap_of_models_mappingCone_upper
    hF K I L J q hq r hr f m hm a hcone n hn

end CategoryTheory.Functor

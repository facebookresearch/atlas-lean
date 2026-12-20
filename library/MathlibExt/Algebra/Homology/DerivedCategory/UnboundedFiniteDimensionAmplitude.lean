/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedDerivedCochainModel
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveTailFiniteDimensionVanishing

/-!
# Upper amplitude of total right derivation on lower-unbounded inputs

Let `F` be left-exact and additive on a Grothendieck abelian category, and assume
an explicit ordinary coefficient dimension bound `d`. A termwise-injective
K-injective replacement of `K` retains its cohomological upper bound `b`.
Finite dimension shifting kills the cohomology of its termwise image above
`b+d`, and the canonical total-derived unit identifies this computation with
`RF(K)`. The input `K` belongs to the unbounded derived category.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The total-derived cohomology vanishes above `b+d` for every input
with cohomology at most `b`, including a potentially unbounded lower tail. -/
theorem isZero_totalRightDerived_homology_of_unbounded_coefficient_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (b i : ℤ) [K.IsLE b] (hi : b+(d : ℤ) < i) :
    IsZero ((DerivedCategory.homologyFunctor D i).obj (RF.obj K)) := by
  let M := DerivedCategory.Q.objPreimage K
  let I := (CochainComplex.kInjectiveResolutionFunctor C).obj M
  let q := (CochainComplex.kInjectiveResolutionInclusion C).app M
  letI hq : QuasiIso q := by dsimp [q]; infer_instance
  letI hI : I.IsKInjective := by dsimp [I]; infer_instance
  letI hterms : ∀ j : ℤ, Injective (I.X j) := by
    intro j
    dsimp [I]
    infer_instance
  let eI : DerivedCategory.Q.obj I ≅ K :=
    (asIso (DerivedCategory.Q.map q)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso K
  letI hQI : (DerivedCategory.Q.obj I).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso eI.symm b
  letI hbound : I.IsLE b := (DerivedCategory.isLE_Q_obj_iff I b).1 hQI
  have hz := F.isZero_mappedInjectiveTail_homology_of_coefficient_bound d hF I b i hi
  let e : RF.obj K ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    (RF.mapIso (DerivedCategory.Q.objObjPreimageIso K)).symm ≪≫
      F.totalRightDerivedFunctorialModelIso.app M
  exact hz.of_iso ((DerivedCategory.homologyFunctor D i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors D i).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))

/-- The primitive ordinary coefficient dimension bound gives upper amplitude
`d` for the canonical total right-derived functor on all upper-bounded inputs. -/
theorem totalRightDerived_isLE_of_unbounded_coefficient_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (b : ℤ) [K.IsLE b] :
    (RF.obj K).IsLE (b+(d : ℤ)) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact F.isZero_totalRightDerived_homology_of_unbounded_coefficient_bound d hF K b i hi

end CategoryTheory.Functor

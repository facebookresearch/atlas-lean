/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovE2
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFiltration
import Mathlib.Tactic

/-!
# The lowest original right-derived Postnikov edge

For an original native derived input in degrees at least `a`, its
`τ^{<a+1}` truncation is the adjacent interval `[a,a+1)`. The earned
finite truncation comparison in degree `a`, the actual single-object
comparison and the original derived shift sequence give
`Hᵃ(R⁺F(X)) ≅ R⁰F(Hᵃ(X))`.

This is natural on the native subcategory of inputs in degrees at least
`a`. For a left exact additive `F`, the canonical `R⁰F ≅ F` gives the
corresponding lowest edge to `F(Hᵃ(X))`. No convergence or supplied page
comparison enters this construction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- At the original lower bound, the upper truncation is the actual
adjacent native interval. -/
def nativeRightDerivedPostnikovLowestIntervalIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    ((DerivedCategory.Plus.TStructure.t (C := C)).truncLT (a+1)).obj X ≅
      nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C)) X a (a+1) :=
  asIso (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a).app
    (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT (a+1)).obj X))

/-- The lowest target comparison is computed from original truncation,
the adjacent interval and the actual derived singleton. -/
def nativeRightDerivedPostnikovLowestEdgeIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (DerivedCategory.Plus.homologyFunctor D a).obj (F.rightDerivedFunctorPlus.obj X) ≅
      (F.rightDerived 0).obj ((DerivedCategory.Plus.homologyFunctor C a).obj X) :=
  (nativeRightDerivedPostnikovTruncLTIso F X (a+1) a (by omega)).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor D a).mapIso
      (F.rightDerivedFunctorPlus.mapIso (nativeRightDerivedPostnikovLowestIntervalIso X a)) ≪≫
    (DerivedCategory.Plus.homologyFunctor D a).mapIso
      (F.rightDerivedFunctorPlus.mapIso (nativeRightDerivedPostnikovIntervalSingleIso X a)) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
      F.rightDerivedFunctorPlus 0 a a (by omega)).app
      ((DerivedCategory.Plus.homologyFunctor C a).obj X) ≪≫
    (F.rightDerivedFunctorPlusSingleIso 0).app
      ((DerivedCategory.Plus.homologyFunctor C a).obj X)

/-- The lowest edge retains the actual native truncation and singleton
maps in its hom, including the original shift by -a. -/
@[simp]
theorem nativeRightDerivedPostnikovLowestEdgeIso_hom
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (nativeRightDerivedPostnikovLowestEdgeIso F X a).hom =
      (nativeRightDerivedPostnikovTruncLTIso F X (a+1) a (by omega)).inv ≫
        (DerivedCategory.Plus.homologyFunctor D a).map
          (F.rightDerivedFunctorPlus.map (nativeRightDerivedPostnikovLowestIntervalIso X a).hom) ≫
        (DerivedCategory.Plus.homologyFunctor D a).map
          (F.rightDerivedFunctorPlus.map (nativeRightDerivedPostnikovIntervalSingleIso X a).hom) ≫
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
          F.rightDerivedFunctorPlus 0 a a (by omega)).hom.app
          ((DerivedCategory.Plus.homologyFunctor C a).obj X) ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app
          ((DerivedCategory.Plus.homologyFunctor C a).obj X) := rfl

/-- On the native subcategory with the original lower bound, the
truncation-to-interval map is a natural isomorphism. -/
def nativeRightDerivedPostnikovLowestIntervalNatIso (a : ℤ) :
    ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        (DerivedCategory.Plus.TStructure.t (C := C)).truncLT (a+1) ≅
      ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        (DerivedCategory.Plus.TStructure.t (C := C)).truncGELT a (a+1) := by
  let I := ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι
  let τ := Functor.whiskerLeft
    (I ⋙ (DerivedCategory.Plus.TStructure.t (C := C)).truncLT (a+1))
    ((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a)
  haveI : ∀ X, IsIso (τ.app X) := fun X => by
    letI : X.obj.IsGE a := ⟨X.property⟩
    change IsIso (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a).app
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT (a+1)).obj X.obj))
    infer_instance
  letI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso τ

/-- The lowest edge is a natural isomorphism on the actual native
subcategory of inputs with the original lower bound. -/
def nativeRightDerivedPostnikovLowestEdgeNatIso (a : ℤ) :
    ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D a ≅
      ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        DerivedCategory.Plus.homologyFunctor C a ⋙ F.rightDerived 0 :=
  Functor.isoWhiskerLeft ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι
      (nativeRightDerivedPostnikovTruncLTNatIso F (a+1) a (by omega)).symm ≪≫
    Functor.isoWhiskerRight (nativeRightDerivedPostnikovLowestIntervalNatIso (C := C) a)
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D a) ≪≫
    Functor.isoWhiskerLeft ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι
      (Functor.isoWhiskerRight
        (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) a)
        (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D a)) ≪≫
    Functor.isoWhiskerLeft
      (((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        DerivedCategory.Plus.homologyFunctor C a)
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
        F.rightDerivedFunctorPlus 0 a a (by omega)) ≪≫
    Functor.isoWhiskerLeft
      (((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        DerivedCategory.Plus.homologyFunctor C a)
      (F.rightDerivedFunctorPlusSingleIso 0)

/-- The left exact lowest edge uses the native degree-zero right-derived
comparison of the actual coefficient functor. -/
def nativeRightDerivedPostnikovLowestEdgeToFunctorIso [PreservesFiniteLimits F]
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (DerivedCategory.Plus.homologyFunctor D a).obj (F.rightDerivedFunctorPlus.obj X) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C a).obj X) :=
  nativeRightDerivedPostnikovLowestEdgeIso F X a ≪≫
    F.rightDerivedZeroIsoSelf.app ((DerivedCategory.Plus.homologyFunctor C a).obj X)

/-- The left exact comparison is natural on the original lower-supported
subcategory, through the native degree-zero comparison. -/
def nativeRightDerivedPostnikovLowestEdgeToFunctorNatIso [PreservesFiniteLimits F]
    (a : ℤ) :
    ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D a ≅
      ((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        DerivedCategory.Plus.homologyFunctor C a ⋙ F :=
  nativeRightDerivedPostnikovLowestEdgeNatIso F a ≪≫
    Functor.isoWhiskerLeft
      (((DerivedCategory.Plus.TStructure.t (C := C)).ge a).ι ⋙
        DerivedCategory.Plus.homologyFunctor C a) F.rightDerivedZeroIsoSelf

end CategoryTheory.Functor

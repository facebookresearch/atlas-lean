/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.DimensionCriterion
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Transport of ordinary dimension through actual coefficient charts

A natural coefficient isomorphism gives an actual isomorphism of mapped
resolutions and hence of their computed ordinary right-derived objects.
It transports the dimension bound without an assumed derived comparison.
An exact additive coefficient functor has dimension zero: each positive
short complex of the actual injective resolution remains exact after it is
mapped. These supply further genuine inputs to the upper-amplitude theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- A natural coefficient isomorphism on a specified complex, retaining
its component on every actual term and its native naturality square. -/
def coefficientComplexIso {ι : Type*} {c : ComplexShape ι}
    (e : F ≅ G) (I : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).obj I ≅ (G.mapHomologicalComplex c).obj I :=
  HomologicalComplex.Hom.isoOfComponents (fun i => e.app (I.X i))
    (by
      intro i j _
      exact (e.hom.naturality (I.d i j)).symm)

/-- Compute the ordinary right-derived coefficient isomorphism using
the same specified actual injective resolution on both sides. -/
def rightDerivedCoefficientIso (e : F ≅ G) {X : C}
    (I : InjectiveResolution X) (p : ℕ) :
    (F.rightDerived p).obj X ≅ (G.rightDerived p).obj X :=
  I.isoRightDerivedObj F p ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) p).mapIso
      (coefficientComplexIso e I.cocomplex) ≪≫
        (I.isoRightDerivedObj G p).symm

/-- Natural coefficient isomorphisms preserve finite ordinary dimension,
through actual computed maps rather than a desired derived-functor iso input. -/
lemma hasOrdinaryRightDerivedDimensionLE_iff_of_iso (e : F ≅ G) (d : ℕ) :
    F.HasOrdinaryRightDerivedDimensionLE d ↔ G.HasOrdinaryRightDerivedDimensionLE d := by
  constructor
  · intro h X p hp
    let I : InjectiveResolution X :=
      Classical.choice (HasInjectiveResolution.out (Z := X))
    exact (h X p hp).of_iso (rightDerivedCoefficientIso e I p).symm
  · intro h X p hp
    let I : InjectiveResolution X :=
      Classical.choice (HasInjectiveResolution.out (Z := X))
    exact (h X p hp).of_iso (rightDerivedCoefficientIso e I p)

/-- The upper-amplitude property is invariant under an actual natural
coefficient isomorphism, with the original injective complex retained. -/
lemma hasInjectiveUpperAmplitudeLE_iff_of_iso (e : F ≅ G) (d : ℕ) :
    F.HasInjectiveUpperAmplitudeLE d ↔ G.HasInjectiveUpperAmplitudeLE d := by
  constructor
  · intro h I hInj a hI n hn
    exact (h I hInj a hI n hn).of_iso
      ((homologyFunctor D (ComplexShape.up ℤ) n).mapIso (coefficientComplexIso e I)).symm
  · intro h I hInj a hI n hn
    exact (h I hInj a hI n hn).of_iso
      ((homologyFunctor D (ComplexShape.up ℤ) n).mapIso (coefficientComplexIso e I))

variable (F)

/-- An exact additive coefficient functor has ordinary dimension zero,
because each positive short complex of the actual injective resolution
remains exact. No vanishing in a derived stage is supplied as a premise. -/
lemma hasOrdinaryRightDerivedDimensionLE_zero_of_exact
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.HasOrdinaryRightDerivedDimensionLE 0 := by
  intro X p hp
  cases p with
  | zero => omega
  | succ p =>
    let I : InjectiveResolution X :=
      Classical.choice (HasInjectiveResolution.out (Z := X))
    have hExact : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).ExactAt (p + 1) := by
      change ((I.cocomplex.sc (p + 1)).map F).Exact
      exact (I.cocomplex_exactAt_succ p).map F
    exact hExact.isZero_homology.of_iso (I.isoRightDerivedObj F (p + 1))

end CategoryTheory.Functor

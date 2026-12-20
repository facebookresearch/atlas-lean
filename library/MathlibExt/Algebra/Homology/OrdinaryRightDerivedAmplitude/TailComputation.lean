/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.InjectiveCycleTail
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Ordinary right-derived computation from the actual injective tail

In positive degree, the unsigned tail and the original complex have the
same three adjacent terms. Applying an additive functor commutes with this
restriction. The native computation using the constructed injective
resolution therefore identifies an ordinary right-derived object of the
actual cycles with cohomology of the mapped original complex.
No lower bound or left-exactness of the functor is needed for this comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (I : CochainComplex C ℤ)

/-- The actual additive map of an unsigned tail is the unsigned tail
of the mapped original complex, with identity component charts. -/
def mapCycleTailIso (i : ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (cycleTail I i) ≅
      cycleTail ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) i :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (by
      intro p q hpq
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl)

/-- The actual mapped tail cohomology is the original mapped cohomology
in its explicit positive integer degree. -/
def mapCycleTailPositiveHomologyIso (i : ℤ) (p : ℕ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (cycleTail I i)).homology (p + 1) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology
        (i + (p : ℤ) + 1) :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) (p + 1)).mapIso
      (mapCycleTailIso F I i) ≪≫
    cycleTailPositiveHomologyIso
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) i p

variable [HasInjectiveResolutions C] [∀ j : ℤ, Injective (I.X j)]

/-- Native ordinary right-derived computation in the constructed
actual cycle resolution, followed by the explicit positive tail chart. -/
def rightDerivedCycleTailIso (a : ℤ)
    (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (i : ℤ) (hi : a ≤ i) (p : ℕ) :
    (F.rightDerived (p + 1)).obj (I.cycles i) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology
        (i + (p : ℤ) + 1) :=
  (cycleTailInjectiveResolution I a hI i hi).isoRightDerivedObj F (p + 1) ≪≫
    mapCycleTailPositiveHomologyIso F I i p

/-- Ordinary vanishing on the actual initial cycles transports to
mapped-complex vanishing through the constructed native tail computation. -/
lemma mappedHomology_isZero_of_rightDerivedCycleTail (a : ℤ)
    (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (i : ℤ) (hi : a ≤ i) (p : ℕ)
    (h : IsZero ((F.rightDerived (p + 1)).obj (I.cycles i))) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology
      (i + (p : ℤ) + 1)) :=
  h.of_iso (rightDerivedCycleTailIso F I a hI i hi p).symm

end CochainComplex.OrdinaryRightDerivedAmplitude

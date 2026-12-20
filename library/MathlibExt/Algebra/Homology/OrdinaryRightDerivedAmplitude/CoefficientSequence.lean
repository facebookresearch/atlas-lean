/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.UpperBound
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Functor

/-!
# Ordinary dimension bounds from coefficient sequences on injectives

A coefficient sequence that is short exact on injective objects becomes
an actual short exact sequence of mapped injective resolutions. The native
complex homology sequence, together with native ordinary computation on
those resolutions, bounds the ordinary right-derived dimension of its
first functor. No exactness or vanishing of a filtration stage is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex
open HomologicalComplex.HomologySequence

universe u v u' v'

namespace CategoryTheory.Functor.OrdinaryRightDerivedDimension

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (S : ShortComplex (C ⥤ D)) [S.X₁.Additive] [S.X₂.Additive] [S.X₃.Additive]

/-- Evaluate the actual coefficient maps at an object. -/
def coefficientObjectSequence (X : C) : ShortComplex D where
  X₁ := S.X₁.obj X
  X₂ := S.X₂.obj X
  X₃ := S.X₃.obj X
  f := S.f.app X
  g := S.g.app X
  zero := by
    have h := congrArg (fun τ : S.X₁ ⟶ S.X₃ => τ.app X) S.zero
    simpa only [NatTrans.comp_app, NatTrans.zero_app] using h

/-- Map a specified cochain complex by the three coefficient functors. -/
def coefficientComplexSequence (I : CochainComplex C ℕ) :
    ShortComplex (CochainComplex D ℕ) where
  X₁ := (S.X₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  X₂ := (S.X₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  X₃ := (S.X₃.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  f := (NatTrans.mapHomologicalComplex S.f (ComplexShape.up ℕ)).app I
  g := (NatTrans.mapHomologicalComplex S.g (ComplexShape.up ℕ)).app I
  zero := by
    apply HomologicalComplex.hom_ext
    intro i
    change S.f.app (I.X i) ≫ S.g.app (I.X i) = 0
    exact (coefficientObjectSequence S (I.X i)).zero

/-- Short exactness on injective objects gives short exactness of the
actual mapped-resolution complex sequence. -/
lemma coefficientComplexSequence_shortExact
    (hS : ∀ X : C, Injective X → (coefficientObjectSequence S X).ShortExact)
    (I : CochainComplex C ℕ) [∀ i : ℕ, Injective (I.X i)] :
    (coefficientComplexSequence S I).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change (coefficientObjectSequence S (I.X i)).ShortExact
  exact hS (I.X i) inferInstance

/-- An actual coefficient sequence on injectives yields the ordinary
dimension bound `max d₂ (d₃ + 1)` for its first coefficient functor. -/
lemma dimensionLE_first_of_coefficientSequence
    (hS : ∀ X : C, Injective X → (coefficientObjectSequence S X).ShortExact)
    {d₂ d₃ : ℕ} (h₂ : S.X₂.HasOrdinaryRightDerivedDimensionLE d₂)
    (h₃ : S.X₃.HasOrdinaryRightDerivedDimensionLE d₃) :
    S.X₁.HasOrdinaryRightDerivedDimensionLE (max d₂ (d₃ + 1)) := by
  intro X p hp
  cases p with
  | zero => omega
  | succ p =>
    let I : InjectiveResolution X := Classical.choice (HasInjectiveResolution.out (Z := X))
    let T := coefficientComplexSequence S I.cocomplex
    have hT : T.ShortExact := coefficientComplexSequence_shortExact S hS I.cocomplex
    have h₂' : IsZero (T.X₂.homology (p + 1)) :=
      (h₂ X (p + 1) (by omega)).of_iso (I.isoRightDerivedObj S.X₂ (p + 1)).symm
    have h₃' : IsZero (T.X₃.homology p) :=
      (h₃ X p (by omega)).of_iso (I.isoRightDerivedObj S.X₃ p).symm
    have h₁' : IsZero (T.X₁.homology (p + 1)) :=
      (hT.homology_exact₁ p (p + 1) rfl).isZero_of_both_isZero h₃' h₂'
    exact h₁'.of_iso (I.isoRightDerivedObj S.X₁ (p + 1))

/-- The middle coefficient functor has ordinary dimension at most the
maximum of the two outside dimensions, using the actual mapped resolution. -/
lemma dimensionLE_middle_of_coefficientSequence
    (hS : ∀ X : C, Injective X → (coefficientObjectSequence S X).ShortExact)
    {d₁ d₃ : ℕ} (h₁ : S.X₁.HasOrdinaryRightDerivedDimensionLE d₁)
    (h₃ : S.X₃.HasOrdinaryRightDerivedDimensionLE d₃) :
    S.X₂.HasOrdinaryRightDerivedDimensionLE (max d₁ d₃) := by
  intro X p hp
  let I : InjectiveResolution X := Classical.choice (HasInjectiveResolution.out (Z := X))
  let T := coefficientComplexSequence S I.cocomplex
  have hT : T.ShortExact := coefficientComplexSequence_shortExact S hS I.cocomplex
  have h₁' : IsZero (T.X₁.homology p) :=
    (h₁ X p (by omega)).of_iso (I.isoRightDerivedObj S.X₁ p).symm
  have h₃' : IsZero (T.X₃.homology p) :=
    (h₃ X p (by omega)).of_iso (I.isoRightDerivedObj S.X₃ p).symm
  have h₂' : IsZero (T.X₂.homology p) :=
    (hT.homology_exact₂ p).isZero_of_both_isZero h₁' h₃'
  exact h₂'.of_iso (I.isoRightDerivedObj S.X₂ p)

/-- The last coefficient functor has ordinary dimension bounded by the
middle dimension and one less than the first dimension. Natural subtraction
retains the degree-zero case without imposing a positive dimension. -/
lemma dimensionLE_last_of_coefficientSequence
    (hS : ∀ X : C, Injective X → (coefficientObjectSequence S X).ShortExact)
    {d₁ d₂ : ℕ} (h₁ : S.X₁.HasOrdinaryRightDerivedDimensionLE d₁)
    (h₂ : S.X₂.HasOrdinaryRightDerivedDimensionLE d₂) :
    S.X₃.HasOrdinaryRightDerivedDimensionLE (max (d₁ - 1) d₂) := by
  intro X p hp
  let I : InjectiveResolution X := Classical.choice (HasInjectiveResolution.out (Z := X))
  let T := coefficientComplexSequence S I.cocomplex
  have hT : T.ShortExact := coefficientComplexSequence_shortExact S hS I.cocomplex
  have h₂' : IsZero (T.X₂.homology p) :=
    (h₂ X p (by omega)).of_iso (I.isoRightDerivedObj S.X₂ p).symm
  have h₁' : IsZero (T.X₁.homology (p + 1)) :=
    (h₁ X (p + 1) (by omega)).of_iso (I.isoRightDerivedObj S.X₁ (p + 1)).symm
  have h₃' : IsZero (T.X₃.homology p) :=
    (hT.homology_exact₃ p (p + 1) rfl).isZero_of_both_isZero h₂' h₁'
  exact h₃'.of_iso (I.isoRightDerivedObj S.X₃ p)

end CategoryTheory.Functor.OrdinaryRightDerivedDimension

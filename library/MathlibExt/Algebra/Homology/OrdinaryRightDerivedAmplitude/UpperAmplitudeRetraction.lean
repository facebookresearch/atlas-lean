/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.DimensionRetraction
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.ShiftedModels

/-!
# Injective upper-amplitude bounds under original natural retractions

The ordinary dimension criterion transports an injective upper-amplitude bound along
an original natural retraction. The resulting cochain and shifted-model bounds retain
the original termwise-injective models and their actual cohomology objects.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An original natural retraction carries an injective upper-amplitude bound to its
source functor. -/
lemma hasInjectiveUpperAmplitudeLE_of_originalRetraction
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hG : G.HasInjectiveUpperAmplitudeLE d) :
    F.HasInjectiveUpperAmplitudeLE d := by
  apply (hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude F d).mp
  exact hasOrdinaryRightDerivedDimensionLE_of_originalRetraction α β h
    ((hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude G d).mpr hG)

/-- An obstruction to an injective upper-amplitude bound passes from an original
retract to the larger functor. -/
lemma not_hasInjectiveUpperAmplitudeLE_of_originalRetraction
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hF : ¬F.HasInjectiveUpperAmplitudeLE d) :
    ¬G.HasInjectiveUpperAmplitudeLE d := by
  intro hG
  exact hF (hasInjectiveUpperAmplitudeLE_of_originalRetraction α β h hG)

/-- Two successive original natural retractions carry the same injective
upper-amplitude bound to the first functor. -/
lemma hasInjectiveUpperAmplitudeLE_of_two_originalRetractions
    (α : F ⟶ G) (β : G ⟶ F) (γ : G ⟶ H) (δ : H ⟶ G)
    (hFG : α ≫ β = 𝟙 F) (hGH : γ ≫ δ = 𝟙 G) {d : ℕ}
    (hH : H.HasInjectiveUpperAmplitudeLE d) :
    F.HasInjectiveUpperAmplitudeLE d :=
  hasInjectiveUpperAmplitudeLE_of_originalRetraction α β hFG
    (hasInjectiveUpperAmplitudeLE_of_originalRetraction γ δ hGH hH)

/-- An ordinary dimension bound on the larger functor bounds the actual cohomology
of the mapped termwise-injective complex for the original retract. -/
lemma mappedInjectiveComplex_upper_isZero_of_originalRetraction
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  exact mappedInjectiveComplex_upper_isZero F
    (hasOrdinaryRightDerivedDimensionLE_of_originalRetraction α β h hG) I a hI n hn

/-- The transported injective upper-amplitude bound applies directly to the
original termwise-injective complex and its given cohomology bound. -/
lemma mappedInjectiveComplex_upper_isZero_of_originalRetraction_upperAmplitude
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hG : G.HasInjectiveUpperAmplitudeLE d)
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  exact (hasInjectiveUpperAmplitudeLE_of_originalRetraction α β h hG) I
    (fun j => inferInstance) a hI n hn

/-- A shifted termwise-injective model retains the original numerical bound after
transport along the original natural retraction. -/
lemma mappedInjectiveModel_shift_upper_isZero_of_originalRetraction
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hG : G.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (q : K⟦s⟧ ⟶ I) [QuasiIso q]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  exact mappedInjectiveModel_shift_upper_isZero F
    (hasOrdinaryRightDerivedDimensionLE_of_originalRetraction α β h hG)
    K a s I q n hn

end CategoryTheory.Functor

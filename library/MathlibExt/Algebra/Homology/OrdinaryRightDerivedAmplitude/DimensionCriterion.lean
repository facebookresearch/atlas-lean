/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.UpperBound
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# The next ordinary derived degree characterizes finite dimension

Testing degree `d + 1` on every object suffices: an actual integer extension
of an injective resolution and its constructed cycle tail then detect every
higher ordinary degree. Equivalently, dimension at most `d` is precisely the
upper-amplitude bound on all actual termwise-injective complexes bounded
above in cohomology. No lower bound on those complexes is imposed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  {X : C} (R : InjectiveResolution X)

/-- The actual cycles in degree zero of the integer extension of an
injective resolution are its original object, via its actual augmentation. -/
def integerResolutionCyclesIso : R.cochainComplex.cycles 0 ≅ X :=
  R.cochainComplex.isoHomologyπ (-1) 0 (by simp)
      ((CochainComplex.isZero_of_isStrictlyGE (K := R.cochainComplex)
        0 (-1) (by omega)).eq_of_src _ _) ≪≫
    (asIso (homologyMap R.ι' 0)).symm ≪≫
      singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X

/-- The actual integer injective resolution computes every positive
ordinary degree, using the unsigned cycle-tail comparison and its actual
zero-cycle augmentation chart. -/
def rightDerivedPositiveIntegerResolutionIso (p : ℕ) :
    (F.rightDerived (p + 1)).obj X ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex).homology
        ((p : ℤ) + 1) :=
  (F.rightDerived (p + 1)).mapIso (integerResolutionCyclesIso R).symm ≪≫
    rightDerivedCycleTailIso F R.cochainComplex 0
      (fun j hj => CochainComplex.isZero_of_isLE (K := R.cochainComplex) 0 j hj)
      0 le_rfl p ≪≫ eqToIso (by simp only [zero_add])

end CochainComplex.OrdinaryRightDerivedAmplitude

namespace CategoryTheory.Functor

open CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The upper-amplitude property is tested on actual termwise-injective
complexes, allowing arbitrary negative degrees and every original upper
cohomology bound. The only vanishing premise concerns the original complex. -/
def HasInjectiveUpperAmplitudeLE (d : ℕ) : Prop :=
  ∀ (I : CochainComplex C ℤ), (∀ j : ℤ, Injective (I.X j)) →
    ∀ (a : ℤ), (∀ j : ℤ, a < j → IsZero (I.homology j)) →
      ∀ (n : ℤ), a + (d : ℤ) < n →
        IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n)

/-- Vanishing in the single next ordinary degree on every object implies
vanishing in all higher ordinary degrees. The converse is immediate from
the dimension definition; the forward direction uses actual resolutions. -/
lemma hasOrdinaryRightDerivedDimensionLE_iff_next (d : ℕ) :
    F.HasOrdinaryRightDerivedDimensionLE d ↔
      ∀ X : C, IsZero ((F.rightDerived (d + 1)).obj X) := by
  constructor
  · intro h X
    exact h.next_isZero X
  · intro h X p hp
    cases p with
    | zero => omega
    | succ p =>
      let R : InjectiveResolution X :=
        Classical.choice (HasInjectiveResolution.out (Z := X))
      have hmapped := F.mappedInjectiveComplex_upper_isZero_of_next d h
        R.cochainComplex 0
        (fun j hj => CochainComplex.isZero_of_isLE (K := R.cochainComplex) 0 j hj)
        ((p : ℤ) + 1) (by omega)
      exact hmapped.of_iso (rightDerivedPositiveIntegerResolutionIso F R p)

/-- Finite ordinary dimension is equivalent to the actual injective-model
upper-amplitude bound. The reverse direction tests the genuine integer
extension of a native injective resolution of each object. -/
lemma hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude (d : ℕ) :
    F.HasOrdinaryRightDerivedDimensionLE d ↔ F.HasInjectiveUpperAmplitudeLE d := by
  constructor
  · intro h I hInj a hI n hn
    letI : ∀ j : ℤ, Injective (I.X j) := hInj
    exact F.mappedInjectiveComplex_upper_isZero h I a hI n hn
  · intro h
    apply (F.hasOrdinaryRightDerivedDimensionLE_iff_next d).2
    intro X
    let R : InjectiveResolution X :=
      Classical.choice (HasInjectiveResolution.out (Z := X))
    have hmapped := h R.cochainComplex (fun j => inferInstance) 0
      (fun j hj => CochainComplex.isZero_of_isLE (K := R.cochainComplex) 0 j hj)
      ((d : ℤ) + 1) (by omega)
    exact hmapped.of_iso (rightDerivedPositiveIntegerResolutionIso F R d)

/-- Raising the stated upper amplitude preserves the property, without
changing the actual injective model or introducing a lower bound. -/
lemma HasInjectiveUpperAmplitudeLE.mono {d e : ℕ}
    (h : F.HasInjectiveUpperAmplitudeLE d) (hde : d ≤ e) :
    F.HasInjectiveUpperAmplitudeLE e := by
  intro I hInj a hI n hn
  exact h I hInj a hI n (by omega)

end CategoryTheory.Functor

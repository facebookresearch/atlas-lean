/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.UpperBound
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Upper amplitude of actual shifted injective models

A genuine quasi-isomorphism into a termwise-injective complex transports
the source's upper cohomology bound. Ordinary finite right-derived
dimension then bounds the mapped model. Applying this to the native good
upper truncation and its actual shift gives the bound `d - 3` for
`(A.truncLE (-1))⟦2⟧`, without a lower bound on `A` or its model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- An actual quasi-isomorphic injective model inherits the source upper
bound and therefore the mapped upper bound shifted by ordinary dimension. -/
lemma mappedInjectiveModel_upper_isZero {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (q : K ⟶ I) [QuasiIso q] (a : ℤ)
    (hK : ∀ j : ℤ, a < j → IsZero (K.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  apply F.mappedInjectiveComplex_upper_isZero hF I a _ n hn
  intro j hj
  exact (hK j hj).of_iso (asIso (homologyMap q j)).symm

/-- The actual native cohomological upper-bound class calibrates any
quasi-isomorphic injective model of a shifted complex. -/
lemma mappedInjectiveModel_shift_upper_isZero {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (K : CochainComplex C ℤ) (a s : ℤ) [K.IsLE a]
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (q : K⟦s⟧ ⟶ I) [QuasiIso q]
    (n : ℤ) (hn : a - s + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  letI : (K⟦s⟧).IsLE (a - s) :=
    CochainComplex.isLE_shift (K := K) a s (a - s) (by omega)
  exact F.mappedInjectiveModel_upper_isZero hF (K⟦s⟧) I q (a - s)
    (fun j hj => CochainComplex.isZero_of_isLE (K := K⟦s⟧) (a - s) j hj) n hn

/-- The genuine good truncation `τ≤−1 A[2]` has mapped injective-model
cohomology zero above `d - 3`, even for a lower-unbounded source complex. -/
lemma mappedInjectiveModel_truncLE_negOne_shiftTwo_isZero {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (A I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (q : (A.truncLE (-1))⟦(2 : ℤ)⟧ ⟶ I) [QuasiIso q]
    (n : ℤ) (hn : (d : ℤ) - 3 < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  apply F.mappedInjectiveModel_shift_upper_isZero hF (A.truncLE (-1)) (-1) 2 I q n
  omega

/-- In ordinary dimension at most two, the actual shifted negative
truncation model has no nonnegative mapped cohomology. -/
lemma mappedInjectiveModel_truncLE_negOne_shiftTwo_nonnegative_isZero
    (hF : F.HasOrdinaryRightDerivedDimensionLE 2)
    (A I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (q : (A.truncLE (-1))⟦(2 : ℤ)⟧ ⟶ I) [QuasiIso q]
    (n : ℤ) (hn : 0 ≤ n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  apply F.mappedInjectiveModel_truncLE_negOne_shiftTwo_isZero hF A I q n
  omega

end CategoryTheory.Functor

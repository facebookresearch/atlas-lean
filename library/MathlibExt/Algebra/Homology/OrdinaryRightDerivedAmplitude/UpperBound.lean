/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.TailComputation

/-!
# Finite ordinary right-derived dimension bounds upper amplitude

An ordinary cohomological-dimension bound is a bound on the native
right-derived functors on every object. It implies an upper cohomology
bound for the image of any actual termwise-injective complex with an upper
cohomology bound, even when that complex is unbounded below.
The proof cuts out an actual injective resolution of an original cycle
object; neither a stagewise dimension hypothesis nor a model comparison
is supplied as an assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- An upper bound on the native ordinary right-derived functors on all objects. -/
def HasOrdinaryRightDerivedDimensionLE (d : ℕ) : Prop :=
  ∀ (X : C) (p : ℕ), d < p → IsZero ((F.rightDerived p).obj X)

/-- An ordinary dimension bound supplies the required next positive
right-derived vanishing, with no reference to a complex or filtration stage. -/
lemma HasOrdinaryRightDerivedDimensionLE.next_isZero {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d) (X : C) :
    IsZero ((F.rightDerived (d + 1)).obj X) :=
  hF X (d + 1) (by omega)

/-- Ordinary next-degree vanishing on all objects bounds mapped
cohomology of an actual injective complex above `a + d`, without a lower bound. -/
lemma mappedInjectiveComplex_upper_isZero_of_next
    (d : ℕ) (hF : ∀ X : C, IsZero ((F.rightDerived (d + 1)).obj X))
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  let i : ℤ := n - (d : ℤ) - 1
  have hi : a ≤ i := by dsimp [i]; omega
  have h :=
    CochainComplex.OrdinaryRightDerivedAmplitude.mappedHomology_isZero_of_rightDerivedCycleTail
    F I a hI i hi d (hF (I.cycles i))
  have hdeg : i + (d : ℤ) + 1 = n := by dsimp [i]; omega
  simpa only [hdeg] using h

/-- Finite ordinary right-derived dimension gives the actual upper
amplitude bound for any termwise-injective complex, including lower-unbounded ones. -/
lemma mappedInjectiveComplex_upper_isZero {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (a : ℤ) (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (n : ℤ) (hn : a + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) :=
  F.mappedInjectiveComplex_upper_isZero_of_next d (fun X => hF.next_isZero X)
    I a hI n hn

/-- The same ordinary bound sends an actual acyclic injective complex
to an acyclic mapped complex; no boundedness of that complex is needed. -/
lemma mappedInjectiveComplex_acyclic {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (hI : I.Acyclic) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).Acyclic := by
  intro n
  apply (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).exactAt_iff_isZero_homology n).2
  exact F.mappedInjectiveComplex_upper_isZero hF I (n - (d : ℤ) - 1)
    (fun j _ => (hI j).isZero_homology) n (by omega)

end CategoryTheory.Functor

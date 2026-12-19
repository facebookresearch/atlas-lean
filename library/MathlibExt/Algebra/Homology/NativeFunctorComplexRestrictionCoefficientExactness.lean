/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexCoefficientShortExactCriteria
public import MathlibExt.Algebra.Homology.NativeFunctorComplexSequenceMixedCoefficientCoherence

/-!
# Original coefficient exactness under covered index restriction

Restriction reads only original rows at selected objects. For an
arbitrary additive coefficient, intrinsic exactness is retained
without a coverage hypothesis. Surjectivity of the original index
object map reflects every original coefficient degree row, hence
both exactness and short exactness. No global coefficient exactness
or expected assembled comparison is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uK vK uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {K : Type uK} [Category.{vK} K]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  (H : D ⥤ E) [H.Additive]
  (S : ShortComplex (J ⥤ HomologicalComplex D c)) (L : K ⥤ J)

local notation "S'" =>
  S.map ((Functor.whiskeringLeft K J (HomologicalComplex D c)).obj L)
local notation "R" T => (Functor.whiskeringRight T D E).obj H
local notation "A" =>
  (S.map functorToComplexOfFunctors).map ((R J).mapHomologicalComplex c)
local notation "A'" =>
  (S'.map functorToComplexOfFunctors).map ((R K).mapHomologicalComplex c)

/-- Actual coefficient exactness is retained by arbitrary original index restriction. -/
theorem coefficient_ofFunctorShortComplex_exact_restriction
    (h : A.Exact) : A'.Exact := by
  apply (coefficient_ofFunctorShortComplex_exact_iff H S').mpr
  intro k i
  exact (coefficient_ofFunctorShortComplex_exact_iff H S).mp h (L.obj k) i

/-- Actual covered original index restriction reflects all coefficient degree rows of exactness. -/
theorem coefficient_ofFunctorShortComplex_exact_restriction_iff
    (hL : Function.Surjective L.obj) : A'.Exact ↔ A.Exact := by
  constructor
  · intro h
    apply (coefficient_ofFunctorShortComplex_exact_iff H S).mpr
    intro j i
    obtain ⟨k, rfl⟩ := hL j
    exact (coefficient_ofFunctorShortComplex_exact_iff H S').mp h k i
  · exact coefficient_ofFunctorShortComplex_exact_restriction H S L

/-- Actual coefficient short exactness is retained by arbitrary original index restriction. -/
theorem coefficient_ofFunctorShortComplex_shortExact_restriction
    (h : A.ShortExact) : A'.ShortExact := by
  apply (coefficient_ofFunctorShortComplex_shortExact_iff H S').mpr
  intro k i
  exact (coefficient_ofFunctorShortComplex_shortExact_iff H S).mp h (L.obj k) i

/-- Actual covered original index restriction reflects coefficient intrinsic short exactness. -/
theorem coefficient_ofFunctorShortComplex_shortExact_restriction_iff
    (hL : Function.Surjective L.obj) : A'.ShortExact ↔ A.ShortExact := by
  constructor
  · intro h
    apply (coefficient_ofFunctorShortComplex_shortExact_iff H S).mpr
    intro j i
    obtain ⟨k, rfl⟩ := hL j
    exact (coefficient_ofFunctorShortComplex_shortExact_iff H S').mp h k i
  · exact coefficient_ofFunctorShortComplex_shortExact_restriction H S L

/-- Under actual object coverage, original coefficient non-exactness is detected
after restriction. -/
theorem coefficient_ofFunctorShortComplex_not_exact_restriction_iff
    (hL : Function.Surjective L.obj) : ¬ A'.Exact ↔ ¬ A.Exact :=
  not_congr (coefficient_ofFunctorShortComplex_exact_restriction_iff H S L hL)

end HomologicalComplex

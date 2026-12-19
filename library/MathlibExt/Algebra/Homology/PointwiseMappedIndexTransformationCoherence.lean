/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseIndexTransformationHomology
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Actual coefficient and index-transformation homology coherence

Native whiskering and mapNatTrans commute on the original row map.
Its actual coefficient-mapped homology therefore satisfies pointwise
criteria and weak original cycle conditions. The coefficient is only
additive; its action on the actual mapped row replaces no homology by
the image of original homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK vK uJ vJ uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] {L M : K ⥤ J}
  (a : L ⟶ M) (S : ShortComplex (J ⥤ D))

local notation "A" => (Functor.whiskeringLeft K J D).map a
local notation "A'" => (Functor.whiskeringLeft K J E).map a
local notation "R" => (Functor.whiskeringRight K D E).obj H
local notation "R'" => (Functor.whiskeringRight J D E).obj H
local notation "aₖ" k => (evaluation J D).map (a.app k)

/-- The original coefficient-mapped index row is the native index map of the mapped row. -/
theorem mappedIndexTransformation_row_eq :
    R.mapShortComplex.map (S.mapNatTrans A) = (S.map R').mapNatTrans A' := by
  rfl

/-- Native original row equality retains the actual coefficient-mapped homology map. -/
theorem mappedIndexTransformation_homologyMap_eq :
    homologyMap (R.mapShortComplex.map (S.mapNatTrans A)) =
      homologyMap ((S.map R').mapNatTrans A') := by
  exact congrArg homologyMap (mappedIndexTransformation_row_eq H a S)

/-- Evaluations detect zero of the original homology map after both coefficient and index change. -/
theorem mappedIndexTransformation_homologyMap_zero_iff :
    homologyMap (R.mapShortComplex.map (S.mapNatTrans A)) = 0 ↔
      ∀ k : K, homologyMap (H.mapShortComplex.map (S.mapNatTrans (aₖ k))) = 0 := by
  rw [mappedIndexTransformation_homologyMap_eq]
  simpa only [] using indexTransformation_homologyMap_zero_iff a (S.map R')

/-- Evaluations detect monicity of the actual coefficient-mapped original index class map. -/
theorem mappedIndexTransformation_homologyMap_mono_iff :
    Mono (homologyMap (R.mapShortComplex.map (S.mapNatTrans A))) ↔
      ∀ k : K, Mono (homologyMap (H.mapShortComplex.map (S.mapNatTrans (aₖ k)))) := by
  rw [mappedIndexTransformation_homologyMap_eq]
  simpa only [] using indexTransformation_homologyMap_mono_iff a (S.map R')

/-- Evaluations detect epicity of the actual coefficient-mapped original index class map. -/
theorem mappedIndexTransformation_homologyMap_epi_iff :
    Epi (homologyMap (R.mapShortComplex.map (S.mapNatTrans A))) ↔
      ∀ k : K, Epi (homologyMap (H.mapShortComplex.map (S.mapNatTrans (aₖ k)))) := by
  rw [mappedIndexTransformation_homologyMap_eq]
  simpa only [] using indexTransformation_homologyMap_epi_iff a (S.map R')

/-- Native evaluations detect invertibility of the actual mapped original index homology map. -/
theorem mappedIndexTransformation_homologyMap_isIso_iff :
    IsIso (homologyMap (R.mapShortComplex.map (S.mapNatTrans A))) ↔
      ∀ k : K, IsIso (homologyMap (H.mapShortComplex.map (S.mapNatTrans (aₖ k)))) := by
  rw [mappedIndexTransformation_homologyMap_eq]
  simpa only [] using indexTransformation_homologyMap_isIso_iff a (S.map R')

/-- Actual mapped local cycle isomorphisms and first-component epis earn class transport. -/
theorem mappedIndexTransformation_homologyMap_isIso_of_cycles
    (hK : ∀ k : K, IsIso (cyclesMap (H.mapShortComplex.map (S.mapNatTrans (aₖ k)))))
    (h₁ : ∀ k : K, Epi (H.map (S.X₁.map (a.app k)))) :
    IsIso (homologyMap (R.mapShortComplex.map (S.mapNatTrans A))) := by
  apply (mappedIndexTransformation_homologyMap_isIso_iff H a S).mpr
  intro k
  exact isIso_homologyMap_of_isIso_cyclesMap_of_epi (hK k) (h₁ k)

/-- Actual mapped local opcycle isomorphisms and third-component monos earn dual transport. -/
theorem mappedIndexTransformation_homologyMap_isIso_of_opcycles
    (hQ : ∀ k : K, IsIso (opcyclesMap (H.mapShortComplex.map (S.mapNatTrans (aₖ k)))))
    (h₃ : ∀ k : K, Mono (H.map (S.X₃.map (a.app k)))) :
    IsIso (homologyMap (R.mapShortComplex.map (S.mapNatTrans A))) := by
  apply (mappedIndexTransformation_homologyMap_isIso_iff H a S).mpr
  intro k
  exact isIso_homologyMap_of_isIso_opcyclesMap_of_mono (hQ k) (h₃ k)

end CategoryTheory.ShortComplex

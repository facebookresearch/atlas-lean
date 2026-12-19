/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeCoefficientFamilies
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonReindex
public import Mathlib.Tactic

/-!
# A nonzero integer range class lost by filtration refinement

For the identity of the integers, take the zero source filtration at stage
zero and the whole source filtration at each positive stage, with the whole
target throughout. The native range-cokernel diagram has a class of one at
stage zero and vanishes at stage one. The transition therefore kills a
nonzero integer class and its nonzero doubled coefficient class. The actual
coefficient naturality square and finite two-stage reindexing retain these
original points.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap

namespace FilteredRangeIntegerStages

/-- The original integer identity map. -/
def original : ℤ →ₗ[ℤ] ℤ := LinearMap.id

/-- The source filtration changes from zero to the whole integer module. -/
def sourceFiltration (i : ℕ) : Submodule ℤ ℤ := if i = 0 then ⊥ else ⊤

/-- The target filtration is the whole integer module at every index. -/
def targetFiltration (_ : ℕ) : Submodule ℤ ℤ := ⊤

/-- The original source filtration is increasing. -/
lemma source_monotone : Monotone sourceFiltration := by
  intro i j hij
  by_cases hi : i = 0
  · simp [sourceFiltration, hi]
  · have hj : j ≠ 0 := by
      intro h
      apply hi
      exact Nat.eq_zero_of_le_zero (h ▸ hij)
    simp [sourceFiltration, hi, hj]

/-- The original target filtration is increasing. -/
lemma target_monotone : Monotone targetFiltration := fun _ _ _ => le_refl _

/-- The original identity map preserves every source-filtration stage. -/
lemma compatible (i : ℕ) : sourceFiltration i ≤ (targetFiltration i).comap original := by
  intro x hx
  trivial

/-- The actual native cokernel diagram of the original integer filtration. -/
abbrev diagram := original.filteredRangeCokernelDiagram sourceFiltration targetFiltration
  source_monotone target_monotone compatible

/-- The original stage-zero comparison as a module morphism. -/
abbrev zeroComparison := ModuleCat.ofHom
  (original.filteredRangeComparison (sourceFiltration 0) (targetFiltration 0) (compatible 0))

/-- The stage-zero comparison is zero because its original source is zero. -/
lemma zeroComparison_eq_zero : zeroComparison = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (x : ℤ) = 0
  simpa [sourceFiltration] using x.property

/-- The actual stage-zero range contains the original integer one. -/
def rangeOne : original.range ⊓ targetFiltration 0 := ⟨1, ⟨⟨1, rfl⟩, trivial⟩⟩

/-- The native zero-map chart of the actual stage-zero comparison. -/
def zeroStageChart : diagram.obj 0 ≅ ModuleCat.of ℤ (original.range ⊓ targetFiltration 0) :=
  cokernelIsoOfEq zeroComparison_eq_zero ≪≫ cokernelZeroIsoTarget

/-- The native zero-stage chart retains the original range projection. -/
@[reassoc]
lemma zeroStageChart_π : cokernel.π zeroComparison ≫ zeroStageChart.hom = 𝟙 _ := by
  simp only [zeroStageChart, Iso.trans_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

/-- The integer coordinate readout of the actual stage-zero cokernel. -/
def zeroStageReadout : diagram.obj 0 →ₗ[ℤ] ℤ :=
  (original.range ⊓ targetFiltration 0).subtype.comp zeroStageChart.hom.hom

/-- The readout retains every original stage-zero range representative. -/
lemma zeroStageReadout_π (y : original.range ⊓ targetFiltration 0) :
    zeroStageReadout (cokernel.π zeroComparison y) = (y : ℤ) := by
  have he := congrArg
    (fun f : ModuleCat.of ℤ (original.range ⊓ targetFiltration 0) ⟶
      ModuleCat.of ℤ (original.range ⊓ targetFiltration 0) => f y) zeroStageChart_π
  exact congrArg Subtype.val he

/-- The class of the original integer one at stage zero. -/
def zeroStagePoint : diagram.obj 0 := cokernel.π zeroComparison rangeOne

/-- The chosen stage-zero point has original integer readout one. -/
lemma zeroStagePoint_readout : zeroStageReadout zeroStagePoint = 1 := zeroStageReadout_π rangeOne

/-- The chosen stage-zero point is genuinely nonzero. -/
lemma zeroStagePoint_ne_zero : zeroStagePoint ≠ 0 := by
  intro h
  have he := zeroStagePoint_readout
  rw [h, map_zero] at he
  norm_num at he

/-- The original identity is strict at the whole source and target at stage one. -/
lemma one_stage_strict : original.IsStrictAt (sourceFiltration 1) (targetFiltration 1) := by
  change (⊤ : Submodule ℤ ℤ).map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) =
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ).range ⊓ ⊤
  simp

/-- The actual stage-one native range cokernel vanishes. -/
lemma one_stage_isZero : IsZero (diagram.obj 1) :=
  (original.filteredRangeCokernel_isZero_iff (sourceFiltration 1) (targetFiltration 1)
    (compatible 1)).mpr one_stage_strict

/-- The actual filtration transition from stage zero to stage one. -/
abbrev transition := diagram.map (homOfLE (by decide : (0 : ℕ) ≤ 1))

/-- The transition kills the entire original stage-zero cokernel. -/
lemma transition_eq_zero : transition = 0 := one_stage_isZero.eq_of_tgt _ _

/-- The transition kills the specific nonzero class of one. -/
lemma transition_point : transition zeroStagePoint = 0 := by
  rw [transition_eq_zero]
  rfl

/-- The original filtration transition is not a monomorphism. -/
lemma transition_not_mono : ¬Mono transition := by
  intro hm
  have hi := (ModuleCat.mono_iff_injective transition).mp hm
  apply zeroStagePoint_ne_zero
  apply hi
  rw [transition_point, map_zero]

/-- Integer coefficients act through the canonical endomorphism-ring integer map. -/
def coefficients : ℤ →+* Module.End ℤ ℤ := Int.castRingHom (Module.End ℤ ℤ)

/-- The original identity intertwines the integer coefficient operators. -/
lemma coefficients_commute (b : ℤ) : original.comp (coefficients b) =
    (coefficients b).comp original := by
  apply LinearMap.ext
  intro x
  rfl

/-- Every source-filtration stage is invariant under the original integer coefficients. -/
lemma source_invariant (b : ℤ) (i : ℕ) :
    sourceFiltration i ≤ (sourceFiltration i).comap (coefficients b) := by
  by_cases hi : i = 0 <;> simp [sourceFiltration, hi]

/-- Every target-filtration stage is invariant under the original integer coefficients. -/
lemma target_invariant (b : ℤ) (i : ℕ) :
    targetFiltration i ≤ (targetFiltration i).comap (coefficients b) := by
  simp [targetFiltration]

/-- The actual coefficient ring representation on the native filtration diagram. -/
abbrev coefficientDiagram := original.filteredRangeCoefficientDiagramRepresentation
  sourceFiltration targetFiltration source_monotone target_monotone compatible
  coefficients coefficients coefficients_commute source_invariant target_invariant

/-- The original doubled coefficient class at stage zero has integer readout two. -/
lemma doubled_zeroStagePoint_readout :
    zeroStageReadout ((coefficientDiagram 2).app 0 zeroStagePoint) = 2 := by
  have he := original.filteredRangeCokernelMap_apply_π (sourceFiltration 0)
    (targetFiltration 0) (compatible 0)
    (original.coefficientStrictnessSquare (sourceFiltration 0) (targetFiltration 0)
      coefficients coefficients coefficients_commute
      (fun b => source_invariant b 0) (fun b => target_invariant b 0) 2)
    (compatible 0) rangeOne
  change zeroStageReadout
    ((original.coefficientStrictnessSquare (sourceFiltration 0) (targetFiltration 0)
      coefficients coefficients coefficients_commute
      (fun b => source_invariant b 0) (fun b => target_invariant b 0) 2).
      filteredRangeCokernelMap (compatible 0) (compatible 0)
        (cokernel.π zeroComparison rangeOne)) = 2
  rw [he, zeroStageReadout_π]
  change (coefficients 2) (1 : ℤ) = 2
  change (1 : ℤ) + 1 = 2
  norm_num

/-- The original doubled coefficient class is still nonzero before refinement. -/
lemma doubled_zeroStagePoint_ne_zero : (coefficientDiagram 2).app 0 zeroStagePoint ≠ 0 := by
  intro h
  have he := doubled_zeroStagePoint_readout
  rw [h, map_zero] at he
  norm_num at he

/-- The actual transition is natural for the nonzero doubling coefficient operator. -/
lemma transition_coefficient_square :
    transition ≫ (coefficientDiagram 2).app 1 = (coefficientDiagram 2).app 0 ≫ transition :=
  (coefficientDiagram 2).naturality (homOfLE (by decide : (0 : ℕ) ≤ 1))

/-- The actual refinement kills the original nonzero doubled coefficient class. -/
lemma transition_doubled_point : transition ((coefficientDiagram 2).app 0 zeroStagePoint) = 0 := by
  rw [transition_eq_zero]
  rfl

/-- The concrete functor selecting the first two original integer filtration stages. -/
def firstTwoStages : Fin 2 ⥤ ℕ where
  obj i := i.val
  map a := homOfLE a.le
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Canonical finite reindexing retains the original nonzero stage-zero point. -/
lemma firstTwoStages_zero_point :
    (original.filteredRangeCokernelDiagramReindexIso sourceFiltration targetFiltration
      source_monotone target_monotone compatible firstTwoStages).hom.app (0 : Fin 2)
        zeroStagePoint = zeroStagePoint := rfl

end FilteredRangeIntegerStages

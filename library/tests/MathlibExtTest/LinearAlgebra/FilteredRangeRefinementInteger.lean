/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeRefinementCoefficients
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeCombinedRefinement
public import Mathlib.Tactic

/-!
# An actual nonsplit integer source-refinement row

For the identity map of the integers, refine the source from zero to the
even integers while keeping the whole target. The original native cokernel
has an injective integer readout. The refined native cokernel has a nonzero
class of one killed by two, detected by reduction modulo two. The native
refinement map is an epimorphism but has no section; consequently its
constructed short exact row has no splitting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap

namespace FilteredRangeRefinementInteger

/-- The original integer identity map. -/
def original : ℤ →ₗ[ℤ] ℤ := LinearMap.id

/-- The original source filtration is zero. -/
abbrev lower : Submodule ℤ ℤ := ⊥

/-- Integer doubling defines the actual even-integer source filtration. -/
def doubling : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- The refined source filtration is the range of integer doubling. -/
abbrev upper : Submodule ℤ ℤ := doubling.range

/-- The original target filtration is the whole integer module. -/
abbrev target : Submodule ℤ ℤ := ⊤

/-- The two actual source filtrations are nested. -/
lemma lower_le_upper : lower ≤ upper := bot_le

/-- The original identity preserves the refined source filtration. -/
lemma compatible : upper ≤ target.comap original := by
  intro x hx
  trivial

/-- The native cokernel of the original zero-source comparison. -/
abbrev lowerCokernel := original.filteredRangeCokernel lower target
  (lower_le_upper.trans compatible)

/-- The refined native range-comparison cokernel. -/
abbrev upperCokernel := original.filteredRangeCokernel upper target compatible

/-- The actual native source-filtration refinement map. -/
abbrev refinement := original.filteredRangeSourceRefinementCokernelMap
  lower upper target lower_le_upper compatible

/-- The native source-refinement short exact row. -/
abbrev nativeRow := original.filteredRangeSourceRefinementNativeRow
  lower upper target lower_le_upper compatible

/-- The constructed source-refinement row is short exact. -/
lemma nativeRow_shortExact : nativeRow.ShortExact :=
  original.filteredRangeSourceRefinementNativeRow_shortExact
    lower upper target lower_le_upper compatible

/-- The actual original range contains the integer one. -/
def rangeOne : original.range ⊓ target := ⟨1, ⟨⟨1, rfl⟩, trivial⟩⟩

/-- The original lower comparison is zero because its source filtration is zero. -/
lemma lowerComparison_eq_zero : ModuleCat.ofHom
    (original.filteredRangeComparison lower target (lower_le_upper.trans compatible)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact x.property

/-- The native zero-map chart of the original lower comparison. -/
def lowerChart : lowerCokernel ≅ ModuleCat.of ℤ (original.range ⊓ target) :=
  cokernelIsoOfEq lowerComparison_eq_zero ≪≫ cokernelZeroIsoTarget

/-- The lower chart retains its actual original range projection. -/
@[reassoc]
lemma lowerChart_π :
    cokernel.π (ModuleCat.ofHom (original.filteredRangeComparison lower target
      (lower_le_upper.trans compatible))) ≫ lowerChart.hom = 𝟙 _ := by
  simp only [lowerChart, Iso.trans_hom, ← Category.assoc,
    π_comp_cokernelIsoOfEq_hom, cokernelZeroIsoTarget_hom, cokernel.π_desc]

/-- The original integer readout of the lower native cokernel. -/
def lowerReadout : lowerCokernel →ₗ[ℤ] ℤ :=
  (original.range ⊓ target).subtype.comp lowerChart.hom.hom

/-- The lower readout is injective because both its original factors are injective. -/
lemma lowerReadout_injective : Function.Injective lowerReadout :=
  Subtype.val_injective.comp ((ModuleCat.mono_iff_injective lowerChart.hom).mp inferInstance)

/-- The original native lower class of the integer one. -/
def lowerOne : lowerCokernel := cokernel.π (ModuleCat.ofHom
  (original.filteredRangeComparison lower target (lower_le_upper.trans compatible))) rangeOne

/-- The original lower class has integer readout one. -/
lemma lowerOne_readout : lowerReadout lowerOne = 1 := by
  have he := congrArg
    (fun t : ModuleCat.of ℤ (original.range ⊓ target) ⟶
      ModuleCat.of ℤ (original.range ⊓ target) => t rangeOne) lowerChart_π
  exact congrArg Subtype.val he

/-- The original lower native class is nonzero. -/
lemma lowerOne_ne_zero : lowerOne ≠ 0 := by
  intro h
  have he := lowerOne_readout
  rw [h, map_zero] at he
  norm_num at he

/-- The actual native upper class of the integer one. -/
def upperOne : upperCokernel :=
  cokernel.π (ModuleCat.ofHom (original.filteredRangeComparison upper target compatible)) rangeOne

/-- The original coefficient reduction modulo two on the actual filtered range. -/
def rangeReduction : (original.range ⊓ target) →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (original.range ⊓ target).subtype

/-- The original comparison image is killed by the actual coefficient reduction. -/
lemma upperComparison_reduction :
    ModuleCat.ofHom (original.filteredRangeComparison upper target compatible) ≫
      ModuleCat.ofHom rangeReduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := x.property
  change (((x : ℤ) : ZMod 2)) = 0
  rw [← ha]
  change (((2 : ℤ) * a : ℤ) : ZMod 2) = 0
  simp

/-- The native cokernel detector induced by the original reduction modulo two. -/
def upperDetector : upperCokernel →ₗ[ℤ] ZMod 2 :=
  (cokernel.desc (ModuleCat.ofHom (original.filteredRangeComparison upper target compatible))
    (ModuleCat.ofHom rangeReduction) upperComparison_reduction).hom

/-- The native upper class has coefficient detector one. -/
lemma upperOne_detector : upperDetector upperOne = 1 := by
  have he := congrArg (fun t => t rangeOne)
    (cokernel.π_desc (ModuleCat.ofHom (original.filteredRangeComparison upper target compatible))
      (ModuleCat.ofHom rangeReduction) upperComparison_reduction)
  exact he

/-- The refined native quotient class is genuinely nonzero. -/
lemma upperOne_ne_zero : upperOne ≠ 0 := by
  intro h
  have he := upperOne_detector
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- The actual refinement map sends the original integer-one class to the refined class. -/
lemma refinement_lowerOne : refinement lowerOne = upperOne := by
  exact original.filteredRangeCokernelMap_apply_π lower target
    (lower_le_upper.trans compatible) (original.refinementSquare lower_le_upper (le_refl target))
    compatible rangeOne

/-- The refined native class of one is killed by integer two. -/
lemma two_smul_upperOne : (2 : ℤ) • upperOne = 0 := by
  change (2 : ℤ) •
    cokernel.π (ModuleCat.ofHom (original.filteredRangeComparison upper target compatible))
      rangeOne = 0
  rw [← map_smul]
  apply (original.filteredRangeCokernel_π_eq_zero_iff upper target compatible _).mpr
  change (2 : ℤ) ∈ upper.map original
  exact ⟨2, ⟨1, rfl⟩, rfl⟩

/-- The actual native source-refinement map is an epimorphism. -/
lemma refinement_epi : Epi refinement :=
  original.filteredRangeSourceRefinementCokernelMap_epi
    lower upper target lower_le_upper compatible

/-- The actual native refinement epimorphism has no linear section. -/
lemma refinement_no_section :
    ¬∃ s : upperCokernel →ₗ[ℤ] lowerCokernel, refinement.hom.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have ht : (2 : ℤ) • s upperOne = 0 := by
    rw [← map_smul, two_smul_upperOne, map_zero]
  have hr := congrArg lowerReadout ht
  simp only [map_smul, map_zero, smul_eq_mul] at hr
  have hz : lowerReadout (s upperOne) = 0 :=
    (mul_eq_zero.mp hr).resolve_left (by norm_num : (2 : ℤ) ≠ 0)
  have hz' : s upperOne = 0 := lowerReadout_injective (by simpa using hz)
  have he := LinearMap.congr_fun hs upperOne
  change refinement (s upperOne) = upperOne at he
  rw [hz', map_zero] at he
  exact upperOne_ne_zero he.symm

/-- The actual constructed native source-refinement row admits no splitting. -/
lemma nativeRow_no_splitting : ¬Nonempty nativeRow.Splitting := by
  rintro ⟨s⟩
  apply refinement_no_section
  refine ⟨s.s.hom, ?_⟩
  exact congrArg (fun t => t.hom) s.s_g

end FilteredRangeRefinementInteger

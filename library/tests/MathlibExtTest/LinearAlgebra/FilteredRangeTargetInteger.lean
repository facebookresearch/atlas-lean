/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.LinearAlgebra.FilteredRangeRefinementInteger
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeTargetLayerCoefficients

/-!
# The nonsplit integer target-range layer

Keep the zero source filtration and enlarge the target from the even
integers to the whole integer module. The original filtered range contains
the nonzero vector two. Its native target-layer quotient has a nonzero class
of one killed by two and detected by reduction modulo two. The actual native
target-refinement row is short exact and has no splitting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap
open FilteredRangeRefinementInteger

namespace FilteredRangeTargetInteger

/-- The original identity preserves the zero source filtration in the even target. -/
lemma compatible_even : lower ≤ upper.comap original := bot_le

/-- The original even target is contained in the whole target. -/
lemma even_le_target : upper ≤ target := le_top

/-- The actual native target-refinement short exact row. -/
abbrev nativeTargetRow := original.filteredRangeTargetRefinementNativeRow
  lower upper target even_le_target compatible_even

/-- The actual native target-range layer between the even and whole targets. -/
abbrev layer := original.filteredRangeTargetLayer upper target

/-- The native projection from the original whole-range cokernel to the target layer. -/
abbrev layerProjection := original.filteredRangeTargetLayerProjection
  lower upper target even_le_target compatible_even

/-- The native target-refinement row is short exact without a splitting premise. -/
lemma nativeTargetRow_shortExact : nativeTargetRow.ShortExact :=
  original.filteredRangeTargetRefinementNativeRow_shortExact
    lower upper target even_le_target compatible_even

/-- The actual layer class of the original integer one. -/
def layerOne : layer := Submodule.Quotient.mk rangeOne

/-- The actual old-range submodule is killed by the original coefficient reduction. -/
lemma oldRange_reduction : original.filteredRangeTargetOldRange upper target ≤
    rangeReduction.ker := by
  intro x hx
  change (((x : ℤ) : ZMod 2)) = 0
  have he : (x : ℤ) ∈ upper := hx.2
  obtain ⟨a, ha⟩ := he
  rw [← ha]
  change (((2 : ℤ) * a : ℤ) : ZMod 2) = 0
  simp

/-- The original mod-two detector of the actual target-range layer. -/
def layerDetector : layer →ₗ[ℤ] ZMod 2 :=
  (original.filteredRangeTargetOldRange upper target).liftQ
    rangeReduction oldRange_reduction

/-- The actual layer class has coefficient detector one. -/
lemma layerOne_detector : layerDetector layerOne = 1 := rfl

/-- The actual layer class is genuinely nonzero. -/
lemma layerOne_ne_zero : layerOne ≠ 0 := by
  intro h
  have he := layerOne_detector
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- The actual layer class is killed by integer two. -/
lemma two_smul_layerOne : (2 : ℤ) • layerOne = 0 := by
  change (2 : ℤ) •
    (original.filteredRangeTargetOldRange upper target).mkQ rangeOne = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (2 : ℤ) ∈ original.range ⊓ upper
  exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩

/-- The actual target-layer projection retains the original integer-one class. -/
lemma layerProjection_lowerOne : layerProjection lowerOne = layerOne :=
  original.filteredRangeTargetLayerProjection_π lower upper target
    even_le_target compatible_even rangeOne

/-- The actual layer projection is an epimorphism. -/
lemma layerProjection_epi : Epi layerProjection :=
  original.filteredRangeTargetLayerProjection_epi lower upper target
    even_le_target compatible_even

/-- The actual layer projection has no linear section. -/
lemma layerProjection_no_section :
    ¬∃ s : layer →ₗ[ℤ] lowerCokernel, layerProjection.hom.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have ht : (2 : ℤ) • s layerOne = 0 := by
    rw [← map_smul, two_smul_layerOne, map_zero]
  have hr := congrArg lowerReadout ht
  simp only [map_smul, map_zero, smul_eq_mul] at hr
  have hz : lowerReadout (s layerOne) = 0 :=
    (mul_eq_zero.mp hr).resolve_left (by norm_num : (2 : ℤ) ≠ 0)
  have hz' : s layerOne = 0 := lowerReadout_injective (by simpa using hz)
  have he := LinearMap.congr_fun hs layerOne
  change layerProjection (s layerOne) = layerOne at he
  rw [hz', map_zero] at he
  exact layerOne_ne_zero he.symm

/-- The actual native target-refinement row admits no splitting. -/
lemma nativeTargetRow_no_splitting : ¬Nonempty nativeTargetRow.Splitting := by
  rintro ⟨s⟩
  apply layerProjection_no_section
  refine ⟨s.s.hom, ?_⟩
  exact congrArg (fun t => t.hom) s.s_g

/-- The old filtered range retains the genuine nonzero integer vector two. -/
def oldRangeTwo : original.range ⊓ upper := ⟨2, ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩⟩

/-- The old filtered-range vector two is genuinely nonzero. -/
lemma oldRangeTwo_ne_zero : oldRangeTwo ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  change (2 : ℤ) = 0 at he
  norm_num at he

/-- The actual target-refinement map is a monomorphism. -/
lemma targetRefinement_mono : Mono
    (original.filteredRangeTargetRefinementCokernelMap lower upper target
      even_le_target compatible_even) :=
  original.filteredRangeTargetRefinementCokernelMap_mono lower upper target
    even_le_target compatible_even

end FilteredRangeTargetInteger

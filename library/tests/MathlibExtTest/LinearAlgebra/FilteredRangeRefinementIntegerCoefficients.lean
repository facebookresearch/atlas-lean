/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.LinearAlgebra.FilteredRangeTargetInteger

/-!
# Original coefficient operators on nonsplit integer refinement layers

Integer coefficients preserve the zero, even and whole filtrations. The
native doubling coefficient map is nonzero on the original integer cokernel
but kills the nonzero refined quotient class. Its square with the original
refinement map commutes, and the nonsplit target-layer class remains detected
by the original reduction modulo two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap
open FilteredRangeRefinementInteger FilteredRangeTargetInteger

namespace FilteredRangeRefinementIntegerCoefficients

/-- The canonical integer coefficient representation on the original integer module. -/
def coefficients : ℤ →+* Module.End ℤ ℤ := Int.castRingHom (Module.End ℤ ℤ)

/-- Original coefficient operators intertwine the original identity. -/
lemma coefficient_commute (b : ℤ) : original.comp (coefficients b) =
    (coefficients b).comp original := by
  apply LinearMap.ext
  intro x
  rfl

/-- The zero source filtration is invariant under every original coefficient operator. -/
lemma lower_invariant (b : ℤ) : lower ≤ lower.comap (coefficients b) := bot_le

/-- The even source filtration is invariant under every original integer coefficient operator. -/
lemma upper_invariant (b : ℤ) : upper ≤ upper.comap (coefficients b) := by
  rintro x ⟨a, rfl⟩
  refine ⟨coefficients b a, ?_⟩
  change (2 : ℤ) • coefficients b a = coefficients b ((2 : ℤ) • a)
  exact ((coefficients b).map_smul (2 : ℤ) a).symm

/-- The whole target filtration is invariant under every original coefficient operator. -/
lemma target_invariant (b : ℤ) : target ≤ target.comap (coefficients b) := by
  intro x hx
  trivial

/-- The original coefficient ring acts on the lower native range cokernel. -/
abbrev lowerRepresentation := original.filteredRangeCoefficientRepresentation lower target
  coefficients coefficients coefficient_commute lower_invariant target_invariant
  (lower_le_upper.trans compatible)

/-- The original coefficient ring acts on the refined native range cokernel. -/
abbrev upperRepresentation := original.filteredRangeCoefficientRepresentation upper target
  coefficients coefficients coefficient_commute upper_invariant target_invariant compatible

/-- The actual coefficient morphism doubling the lower native cokernel. -/
abbrev lowerDouble := original.filteredRangeCoefficientMap lower target
  coefficients coefficients coefficient_commute lower_invariant target_invariant
  (lower_le_upper.trans compatible) 2

/-- The actual coefficient morphism doubling the upper native cokernel. -/
abbrev upperDouble := original.filteredRangeCoefficientMap upper target
  coefficients coefficients coefficient_commute upper_invariant target_invariant compatible 2

/-- The original coefficient representation makes lower doubling the sum of two identities. -/
lemma lowerDouble_apply (x : lowerCokernel) : lowerDouble x = x + x := by
  have he := congrArg (fun f : Module.End ℤ lowerCokernel => f x)
    (lowerRepresentation.map_add 1 1)
  simpa only [map_one, one_apply_eq_self, LinearMap.add_apply] using he

/-- The original coefficient representation makes upper doubling the sum of two identities. -/
lemma upperDouble_apply (x : upperCokernel) : upperDouble x = x + x := by
  have he := congrArg (fun f : Module.End ℤ upperCokernel => f x)
    (upperRepresentation.map_add 1 1)
  simpa only [map_one, one_apply_eq_self, LinearMap.add_apply] using he

/-- The doubled original integer-one class has integer readout two. -/
lemma lowerDouble_one_readout : lowerReadout (lowerDouble lowerOne) = 2 := by
  rw [lowerDouble_apply, map_add, lowerOne_readout]
  norm_num

/-- The actual coefficient map has a genuinely nonzero original doubled class. -/
lemma lowerDouble_one_ne_zero : lowerDouble lowerOne ≠ 0 := by
  intro h
  have he := lowerDouble_one_readout
  rw [h, map_zero] at he
  norm_num at he

/-- The actual coefficient map kills the nonzero refined quotient class. -/
lemma upperDouble_one : upperDouble upperOne = 0 := by
  rw [upperDouble_apply]
  simpa only [two_smul] using two_smul_upperOne

/-- The original source refinement intertwines the two actual doubling coefficient maps. -/
lemma refinement_doubling_square : lowerDouble ≫ refinement = refinement ≫ upperDouble := by
  apply original.filteredRangeCokernelMap_coefficient lower target
    coefficients coefficients coefficient_commute lower_invariant target_invariant
    (lower_le_upper.trans compatible) original upper target
    coefficients coefficients coefficient_commute upper_invariant target_invariant compatible
    (original.refinementSquare lower_le_upper (le_refl target))
  · intro b
    apply LinearMap.ext
    intro x
    rfl
  · intro b
    apply LinearMap.ext
    intro x
    rfl

/-- Refinement kills the original nonzero doubled integer class through the coefficient square. -/
lemma refinement_lowerDouble_one : refinement (lowerDouble lowerOne) = 0 := by
  have he := congrArg (fun f : lowerCokernel ⟶ upperCokernel => f lowerOne)
    refinement_doubling_square
  change refinement (lowerDouble lowerOne) = upperDouble (refinement lowerOne) at he
  rw [refinement_lowerOne, upperDouble_one] at he
  exact he

/-- The actual target-layer class retains its nonzero mod-two detection. -/
lemma target_layer_one_detected : layerDetector layerOne = 1 ∧ layerOne ≠ 0 :=
  ⟨layerOne_detector, layerOne_ne_zero⟩

/-- Both original refinement rows remain nonsplit alongside the coefficient controls. -/
lemma both_native_rows_nonsplit :
    ¬Nonempty nativeRow.Splitting ∧ ¬Nonempty nativeTargetRow.Splitting :=
  ⟨nativeRow_no_splitting, nativeTargetRow_no_splitting⟩

end FilteredRangeRefinementIntegerCoefficients

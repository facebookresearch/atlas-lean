/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencyDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy Triplet DisplaysTriplet)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumRootedTripletsConsistencyInstance) :
    maximumRootedTripletsConsistencyDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumRootedTripletsConsistencyFeasible i := by
  simp [maximumRootedTripletsConsistencyDec, bitDecode_bitEncode]

/-- The clusters of the rooted tree `((0, 1), 2)` on three species. -/
private abbrev tree01 : Finset (Finset ℕ) := {{0, 1, 2}, {0}, {1}, {2}, {0, 1}}

/-- The clusters of `((0, 1), 2)` form a hierarchy on `{0, 1, 2}`. -/
private theorem tree01_isHierarchy : IsHierarchy (Finset.range 3) tree01 := by
  unfold IsHierarchy
  decide

/-- Three species and the triplet `01|2`, asking for one consistent triplet. -/
private abbrev yes : MaximumRootedTripletsConsistencyInstance := (3, [(0, 1, 2)], 1)

/-- The single-triplet instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The tree `((0, 1), 2)` displays `01|2` through the cluster `{0, 1}`. -/
private theorem yes_feasible : MaximumRootedTripletsConsistencyFeasible yes :=
  ⟨tree01, tree01_isHierarchy, [(0, 1, 2)], List.Sublist.refl _, le_rfl, by
    intro t ht
    rw [List.mem_singleton.mp ht]
    unfold DisplaysTriplet
    decide⟩

/-- The single-triplet instance is accepted. -/
example : maximumRootedTripletsConsistencyDec (bitEncode yes) = true := by
  simp [maximumRootedTripletsConsistencyDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The conflicting triplets `01|2` and `02|1`, asking for both. -/
private abbrev conflict : MaximumRootedTripletsConsistencyInstance := (3, [(0, 1, 2), (0, 2, 1)], 2)

/-- The conflicting instance is well formed. -/
private theorem conflict_wellFormed : WellFormed conflict := by unfold WellFormed; decide

/-- No hierarchy displays both triplets: their clusters would overlap without nesting. -/
private theorem conflict_not_feasible : ¬ MaximumRootedTripletsConsistencyFeasible conflict := by
  rintro ⟨H, hH, R, hR, hlen, hdisp⟩
  have hReq : R = [(0, 1, 2), (0, 2, 1)] :=
    hR.eq_of_length (le_antisymm hR.length_le (by simpa using hlen))
  obtain ⟨C, hC, h0, h1, h2⟩ := hdisp (0, 1, 2) (by simp [hReq])
  obtain ⟨D, hD, g0, g2, g1⟩ := hdisp (0, 2, 1) (by simp [hReq])
  rcases hH.2.2.2 C hC D hD with h | h | h
  · exact g1 (h h1)
  · exact h2 (h g2)
  · exact Finset.disjoint_left.mp h h0 g0

/-- The conflicting instance is rejected although it is well formed. -/
example : maximumRootedTripletsConsistencyDec (bitEncode conflict) = false := by
  simp [maximumRootedTripletsConsistencyDec, bitDecode_bitEncode, conflict_not_feasible]

/-- The triplet `01|2` listed twice, asking for two consistent triplets. -/
private abbrev repeated : MaximumRootedTripletsConsistencyInstance := (3, [(0, 1, 2), (0, 1, 2)], 2)

/-- Counting the repeated entry twice, the tree `((0, 1), 2)` meets the bound two. -/
private theorem repeated_feasible : MaximumRootedTripletsConsistencyFeasible repeated :=
  ⟨tree01, tree01_isHierarchy, [(0, 1, 2), (0, 1, 2)], List.Sublist.refl _, le_rfl, by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    rw [ht]
    unfold DisplaysTriplet
    decide⟩

/-- A repeated triplet makes the instance malformed. -/
private theorem repeated_not_wellFormed : ¬ WellFormed repeated := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance with a repeated triplet is rejected. -/
example : maximumRootedTripletsConsistencyDec (bitEncode repeated) = false := by
  simp [maximumRootedTripletsConsistencyDec, bitDecode_bitEncode, repeated_not_wellFormed]

/-- Malformed: the cherry of a triplet is not listed in increasing order. -/
example : ¬ WellFormed (3, [(1, 0, 2)], 1) := by unfold WellFormed; decide

/-- Malformed: the outgroup repeats a cherry species. -/
example : ¬ WellFormed (3, [(0, 1, 1)], 1) := by unfold WellFormed; decide

/-- Malformed: no species. -/
example : ¬ WellFormed (0, [], 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumRootedTripletsConsistencyDec [true] = false := by
  have h : bitDecode (α := MaximumRootedTripletsConsistencyInstance) [true] = none := rfl
  simp [maximumRootedTripletsConsistencyDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

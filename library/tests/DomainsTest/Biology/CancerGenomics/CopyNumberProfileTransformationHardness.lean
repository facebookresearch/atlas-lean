/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsExactCoverBy3SetsMemNP
import Domains.Biology.CancerGenomics.CopyNumberProfileTransformationHardness

/-!
# Tests for strong NP-hardness of copy-number profile transformation

For the deletions-only, doubling and unconstrained cost functions, the theorem supplies a
polynomial and a reduction from EXACT COVER BY 3-SETS. The reduction must accept one set that covers
its universe, and must reject two sets that leave an element uncovered, a list with a repeated
element, and a truncated input.
-/

namespace DomainsTest.Biology.CancerGenomics.CopyNumberProfileTransformationHardness

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
open WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- The set `{0, 1, 2}` covers the universe `{0, 1, 2}`. -/
private abbrev covered : ExactCoverBy3SetsInstance := (1, [[0, 1, 2]])

/-- No set contains the element `5` of the universe `{0, …, 5}`. -/
private abbrev uncovered : ExactCoverBy3SetsInstance := (2, [[0, 1, 2], [2, 3, 4]])

/-- The second list has a repeated element, although the first one covers the universe. -/
private abbrev malformed : ExactCoverBy3SetsInstance := (1, [[0, 1, 2], [0, 0, 1]])

private theorem dec_covered : exactCoverBy3SetsDec (bitEncode covered) = true := by
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [[0, 1, 2]], List.Sublist.refl _, fun x hx => ?_⟩
  refine ⟨[0, 1, 2], ⟨by simp, ?_⟩, fun s hs => by simpa using hs.1⟩
  change x < 3 at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem dec_uncovered : exactCoverBy3SetsDec (bitEncode uncovered) = false := by
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, sub, hsub, h⟩
  obtain ⟨s, ⟨hs, h5⟩, -⟩ := h 5 (by decide)
  have hmem : s = [0, 1, 2] ∨ s = [2, 3, 4] := by simpa using hsub.subset hs
  rcases hmem with rfl | rfl <;> simp at h5

private theorem dec_malformed : exactCoverBy3SetsDec (bitEncode malformed) = false := by
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

private theorem reduction_decides (f : CostFunction) (hunit : IsUnitCost f)
    (hdel : IsDeletionPermissive f) :
    ∃ (p : Polynomial ℕ) (g : List Bool → List Bool), IsPolyTime g ∧
      boundedTransformationDec f p (g (bitEncode covered)) = true ∧
      boundedTransformationDec f p (g (bitEncode uncovered)) = false ∧
      boundedTransformationDec f p (g (bitEncode malformed)) = false ∧
      boundedTransformationDec f p (g [true]) = false := by
  obtain ⟨p, hp⟩ := boundedTransformationDec_stronglyNPHard f hunit hdel
  obtain ⟨g, hg, hred⟩ := hp exactCoverBy3SetsDec exactCoverBy3Sets_mem_NP
  exact ⟨p, g, hg, (hred _).symm.trans dec_covered, (hred _).symm.trans dec_uncovered,
    (hred _).symm.trans dec_malformed, (hred _).symm.trans rfl⟩

/-- Hardness when only deletions are allowed. -/
example := reduction_decides onlyDeletions isUnitCost_onlyDeletions
  isDeletionPermissive_onlyDeletions

/-- Hardness when an amplification can at most double a copy number. -/
example := reduction_decides dbl isUnitCost_dbl isDeletionPermissive_dbl

/-- Hardness when every event is allowed. -/
example := reduction_decides any isUnitCost_any isDeletionPermissive_any

end DomainsTest.Biology.CancerGenomics.CopyNumberProfileTransformationHardness

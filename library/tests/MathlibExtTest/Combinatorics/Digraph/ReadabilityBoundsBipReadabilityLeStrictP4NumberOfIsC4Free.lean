/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsBipReadabilityLeStrictP4NumberOfIsC4Free

/-!
# Tests for the readability bound of `C₄`-free graphs

The path example contains an induced `P₄` and has readability between two and three. Stars with
their centre on either side check that the upper bound is attained with readability one when
no induced `P₄` exists.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.2 and Lemma 3.3.
-/

namespace MathlibExtTest.Combinatorics.Digraph
namespace ReadabilityBoundsBipReadabilityLeStrictP4NumberOfIsC4Free

open MathlibExt.Combinatorics.Digraph.OverlapReadability

private def path (s p : Bool) : Prop := s = false ∨ p = true

private def pathWeights (s p : Bool) : ℕ := if s = false ∧ p = true then 3 else 1

private theorem path_bounds : 2 ≤ bipReadability path ∧ bipReadability path ≤ 3 := by
  have hC : IsC4Free path := by unfold IsC4Free path; decide
  have hd : IsDecomposition path pathWeights 3 := by
    unfold IsDecomposition path pathWeights
    decide
  have hs : SatisfiesStrictP4Rule path pathWeights := by
    unfold SatisfiesStrictP4Rule path pathWeights
    decide
  constructor
  · by_contra h
    have hh : hub path ≤ 1 := le_trans (hub_le_bipReadability path) (by omega)
    have hp := isBicliqueUnion_iff.mp ((hub_le_one_iff path).mp hh)
    have hf := hp true false true false (by unfold path; decide) (by unfold path; decide)
      (by unfold path; decide)
    exact (by unfold path; decide : ¬ path true false) hf
  · exact le_trans (bipReadability_le_strictP4Number_of_isC4Free path hC)
      (Nat.sInf_le ⟨pathWeights, hd, hs⟩)

private def rightStar (_s p : Bool) : Prop := p = false

private theorem right_star_readability : bipReadability rightStar = 1 := by
  have hC : IsC4Free rightStar := by unfold IsC4Free rightStar; decide
  have hd : IsDecomposition rightStar (fun _ _ => 1) 1 := by
    unfold IsDecomposition rightStar
    decide
  have hs : SatisfiesStrictP4Rule rightStar (fun _ _ => 1) := by
    unfold SatisfiesStrictP4Rule rightStar
    decide
  have hupper := le_trans (bipReadability_le_strictP4Number_of_isC4Free rightStar hC)
    (Nat.sInf_le ⟨(fun _ _ => 1), hd, hs⟩)
  obtain ⟨α, ls, lp, h⟩ := bipReadability_spec rightStar
  have hlower := (isHUBDecomposition_ovDecomposition h).1 false false (by unfold rightStar; decide)
  omega

private def leftStar (s _p : Bool) : Prop := s = false

private theorem left_star_readability : bipReadability leftStar = 1 := by
  have hC : IsC4Free leftStar := by unfold IsC4Free leftStar; decide
  have hd : IsDecomposition leftStar (fun _ _ => 1) 1 := by
    unfold IsDecomposition leftStar
    decide
  have hs : SatisfiesStrictP4Rule leftStar (fun _ _ => 1) := by
    unfold SatisfiesStrictP4Rule leftStar
    decide
  have hupper := le_trans (bipReadability_le_strictP4Number_of_isC4Free leftStar hC)
    (Nat.sInf_le ⟨(fun _ _ => 1), hd, hs⟩)
  obtain ⟨α, ls, lp, h⟩ := bipReadability_spec leftStar
  have hlower := (isHUBDecomposition_ovDecomposition h).1 false false (by unfold leftStar; decide)
  omega

end ReadabilityBoundsBipReadabilityLeStrictP4NumberOfIsC4Free
end MathlibExtTest.Combinatorics.Digraph

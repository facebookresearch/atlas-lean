/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Biology.ComputationalBiology.RootedSPRDistanceHardness
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to rSPR DISTANCE

The reduction gives NP-hardness and tells satisfiable, unsatisfiable and malformed inputs apart.
For the graph with two vertices and one edge, the two trees are at distance exactly `6`.
-/

namespace CSLibExtTest.Biology.ComputationalBiology.RootedSPRDistanceHardness

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

-- The reduction transfers NP-hardness.
example : NPHard rsprDistanceDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_rsprDistance

-- One reduction accepts satisfiable formulas and rejects an empty clause, a contradiction and a
-- malformed bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    rsprDistanceDec (f (encodeCNF [])) = true ∧
    rsprDistanceDec (f (encodeCNF [[(0, true)]])) = true ∧
    rsprDistanceDec (f (encodeCNF [[]])) = false ∧
    rsprDistanceDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    rsprDistanceDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_rsprDistance
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

-- The two trees of the graph with two vertices and one edge have 56 leaves other than the root and
-- are at distance exactly 6: the largest independent sets of this graph have one vertex.
example : (graphInstance 2 [(0, 1)] 8 6).1 = 56 ∧
    RSPRDistanceFeasible (graphInstance 2 [(0, 1)] 8 6) ∧
    ¬RSPRDistanceFeasible (graphInstance 2 [(0, 1)] 8 5) := by
  refine ⟨rfl, ((graphInstance_correct (k := 1) (by decide) rfl (by decide)).mpr
    ⟨{0}, by simp, by simp, by simp⟩).2, fun h => ?_⟩
  obtain ⟨I, hI, hcard, hind⟩ := (graphInstance_correct (N := 2) (E := [(0, 1)]) (B := 8) (K := 5)
    (k := 2) (by decide) rfl (by decide)).mp ⟨by decide, h⟩
  have hsub : I ⊆ Finset.range 2 := fun u hu => Finset.mem_range.mpr (hI u hu)
  have he := Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
  exact hind (0, 1) (by simp) ⟨he ▸ by simp, he ▸ by simp⟩

end CSLibExtTest.Biology.ComputationalBiology.RootedSPRDistanceHardness

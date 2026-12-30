/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HMatchingMemNP
meta import CSLibExt.Complexity.NPComplete.HMatchingMemNP
meta import MathlibExt.Computability.Complexity

/-!
# H-MATCHING verifier tests

The pattern is a three-vertex path and an isolated vertex. Removing the isolated vertex from
its host leaves all edges intact but rules out the copy.
-/

namespace CSLibExtTest.Complexity.NPComplete.HMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete HMatching
open Cslib.Complexity.Karp (edgeGraph)

private abbrev edges : List (ℕ × ℕ) := [(1, 0), (1, 2)]

private theorem valid : PerfectHPacking.ValidPattern 4 edges := by
  let H := edgeGraph 4 edges
  refine ⟨by decide, H.connectedComponentMk 1, ?_⟩
  have h : ({0, 1, 2} : Set (Fin 4)) ⊆ (H.connectedComponentMk 1).supp := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by
        simp [H, edgeGraph, edges]))
    · rfl
    · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by
        simp [H, edgeGraph, edges]))
  have hc := Set.ncard_le_ncard h
  rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)] at hc
  exact hc

private abbrev host (n : ℕ) := bitEncode ((n, edges, 1) : HMatchingInstance)

-- One polynomial-time verifier has a short accepting witness for the four-vertex host but
-- none for the three-vertex host or an undecodable input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (host 4).length ∧ R (host 4, w) = true) ∧
    ∀ x ∈ [host 3, [true]], ¬∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true := by
  obtain ⟨p, R, hp, hR⟩ := hMatching_mem_NP 4 edges valid
  refine ⟨p, R, hp, (hR _).mp ?_, ?_⟩
  · simp only [host, hMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, fun _ => SimpleGraph.Copy.id (edgeGraph 4 edges), ?_⟩
    exact fun i j hij => (hij (Subsingleton.elim i j)).elim
  · intro x hx hw
    have h := (hR x).mpr hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only [host, hMatchingDec, bitDecode_bitEncode, decide_eq_true_eq] at h
      obtain ⟨-, f, -⟩ := h
      have := Fintype.card_le_of_injective _ (f 0).injective
      simp at this
    · have hd : bitDecode (α := HMatchingInstance) [true] = none := rfl
      simp [hMatchingDec, hd] at h

-- Two paths (some edges reversed) and two isolated vertices. A row gives the four images
-- in vertex order and then its row number. Test the actual checker as well as the NP interface.
private def twoPaths : List (ℕ × ℕ) := [(0, 1), (1, 2), (4, 5), (6, 5)]

private def runCheck (x : List Bool) (second : List ℕ) (j : ℕ) : Bool :=
  let w := bitEncode [([0, 1, 2, 3], 0), (second, j)]
  (bitDecode (α := HMatchingInstance × List Row) (delimit x ++ w)).any (check 4 edges)

private def input := bitEncode ((8, twoPaths, 2) : HMatchingInstance)

#guard runCheck input [4, 5, 6, 7] 1
-- Noncanonical encodings of both 8 and 2.
#guard runCheck (delimit [false, false, false] ++ delimit (bitEncode twoPaths) ++ [false])
  [4, 5, 6, 7] 1
-- Repeated row number; overlap at the isolated vertex; collision inside a copy; missing edge.
#guard !runCheck input [4, 5, 6, 7] 0
#guard !runCheck input [4, 5, 6, 3] 1
#guard !runCheck input [4, 5, 6, 6] 1
#guard !runCheck input [4, 6, 5, 7] 1
-- The copies still exist, but a reverse duplicate makes the instance malformed.
#guard !runCheck (bitEncode ((8, (1, 0) :: twoPaths, 2) : HMatchingInstance)) [4, 5, 6, 7] 1

end CSLibExtTest.Complexity.NPComplete.HMatchingMemNP

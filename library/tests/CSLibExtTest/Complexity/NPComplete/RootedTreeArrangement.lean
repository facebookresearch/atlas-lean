/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RootedTreeArrangement
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.Hardness
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.Membership
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.PrefixLayout
meta import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.Hardness
meta import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.Membership
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Tests for the NP-completeness of ROOTED TREE ARRANGEMENT -/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode delimit)
open MinimumLinearArrangement (MinimumLinearArrangementInstance minimumLinearArrangementDec)

-- The original statement, with its exact type.
example :
    rootedTreeArrangementDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rootedTreeArrangementDec :=
  rootedTreeArrangement_npComplete

example : rootedTreeArrangementDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  rootedTreeArrangement_mem_NP

example : Cslib.CookLevin.PolyManyOneRed minimumLinearArrangementDec rootedTreeArrangementDec :=
  minimumLinearArrangementDec_polyManyOneRed_rootedTreeArrangement

/-! ### The verifier -/

example (x : List Bool) : rootedTreeArrangementDec x = true ↔
    ∃ w : List Bool, w.length ≤ 100 * (x.length + 1) ^ 3 ∧ Verification.check x w = true :=
  Verification.dec_iff_check x

private abbrev Certificate := List (ℕ × List ℕ) × List (List ℕ)

private def accepts (i : RootedTreeArrangementInstance) (c : Certificate) : Bool :=
  Verification.check (bitEncode i) (bitEncode c)

/-- A star with center `0` and three leaves. -/
private def star (K : ℕ) : RootedTreeArrangementInstance := (4, [(0, 1), (2, 0), (0, 3)], K)

-- The leaves hang from the center, on three branches.
#guard accepts (star 3)
  ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [0, 3])], [[1], [2], [3]])
-- The same arrangement costs more than `2`.
#guard !accepts (star 2)
  ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [0, 3])], [[1], [2], [3]])
-- The words have any letters, and a record may be repeated.
#guard accepts (star 3)
  ([(0, []), (1, [9]), (2, [8]), (0, []), (3, [7])], [[9], [8], [7]])
-- Two records of the center disagree.
#guard !accepts (star 3)
  ([(0, []), (0, [9]), (1, [9]), (2, [8]), (3, [7])], [[9], [8], [7]])
-- Two leaves have the same word.
#guard !accepts (star 3)
  ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [0, 2])], [[1], [2], [2]])
-- A leaf has no record.
#guard !accepts (star 3) ([(0, [0]), (1, [0, 1]), (2, [0, 2])], [[1], [2], [3]])
-- The word of the leaf `3` does not extend the word of the center.
#guard !accepts (star 3)
  ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [1, 3])], [[1], [2], [3]])
-- The second list has a wrong entry, an entry too few and an entry too many.
#guard !accepts (star 3)
  ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [0, 3])], [[1], [2], [2]])
#guard !accepts (star 3) ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [0, 3])], [[1], [2]])
#guard !accepts (star 3)
  ([(0, [0]), (1, [0, 1]), (2, [0, 2]), (3, [0, 3])], [[1], [2], [3], []])
-- An undecodable certificate.
#guard !Verification.check (bitEncode (star 3)) [true]
-- No edges: the empty certificate works for every positive number of vertices and bound.
#guard accepts (2 ^ 64, [], 1) ([], [])
#guard !accepts (0, [], 1) ([], [])
#guard !accepts (1, [], 0) ([], [])
-- Malformed instances: a loop, an edge in both orientations and an endpoint out of range.
#guard !accepts (1, [(0, 0)], 1) ([(0, [])], [[]])
#guard !accepts (2, [(0, 1), (1, 0)], 2) ([(0, []), (1, [0])], [[0], [0]])
#guard !accepts (2, [(0, 2)], 1) ([(0, []), (2, [0])], [[0]])
-- An undecodable instance.
#guard !Verification.check [true] (bitEncode (([], []) : Certificate))

/-- Three vertices, the bound `2` and the edges with the encoded ends `es`. -/
private def rawEdges (es : List (List Bool × List Bool)) : List Bool :=
  delimit (bitEncode 3) ++
    (delimit (es.flatMap fun e => delimit (delimit e.1 ++ e.2)) ++ bitEncode 2)

-- Both `[false]` and `[false, true]` decode as `2`: a vertex may be written in several ways, and
-- an edge written in two ways is a repeated edge.
#guard bitDecode (rawEdges [([], [false])]) = some ((3, [(0, 2)], 2) : RootedTreeArrangementInstance)
#guard bitDecode (rawEdges [([], [false, true])]) =
  some ((3, [(0, 2)], 2) : RootedTreeArrangementInstance)
#guard Verification.check (rawEdges [([], [false])])
  (bitEncode (([(0, []), (2, [0])], [[0]]) : Certificate))
#guard Verification.check (rawEdges [([], [false, true])])
  (bitEncode (([(0, []), (2, [0])], [[0]]) : Certificate))
#guard !Verification.check (rawEdges [([], [false]), ([], [false, true])])
  (bitEncode (([(0, []), (2, [0])], [[0], [0]]) : Certificate))

/-! ### Proved instances of the decision problem -/

private theorem dec_bitEncode (i : RootedTreeArrangementInstance) :
    rootedTreeArrangementDec (bitEncode i) = true ↔
      WellFormed i ∧ RootedTreeArrangementFeasible i := by
  simp [rootedTreeArrangementDec, bitDecode_bitEncode]

private def triangle (K : ℕ) : RootedTreeArrangementInstance := (3, [(0, 1), (0, 2), (1, 2)], K)

private theorem triangle_wellFormed {K : ℕ} (hK : 0 < K) : WellFormed (triangle K) :=
  ⟨by simp [triangle], hK⟩

-- A triangle on a path costs `1 + 2 + 1`.
example : rootedTreeArrangementDec (bitEncode (triangle 4)) = true := by
  have hw := triangle_wellFormed (K := 4) (by omega)
  refine (dec_bitEncode _).mpr ⟨hw, feasible_of_prefixLayout hw (by decide)
    (W := fun v => List.replicate v ()) ⟨fun u _ v _ h => ?_, by decide, by decide⟩⟩
  simpa using congrArg List.length h

-- Branching does not make it cheaper, unlike for the star.
example : rootedTreeArrangementDec (bitEncode (triangle 3)) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_bitEncode]
  rintro ⟨hw, hf⟩
  obtain ⟨-, W, ⟨hinj, hcomp, hcost⟩, -⟩ := exists_prefixLayout hw hf
  have hne (e : ℕ × ℕ) (he : e ∈ [(0, 1), (0, 2), (1, 2)]) (h : e.1 ≠ e.2) :
      (W e.1).length ≠ (W e.2).length := fun hl =>
    h (hinj (mem_endpoints he).1 (mem_endpoints he).2 ((hcomp e he).elim (·.eq_of_length hl)
      fun h => (h.eq_of_length hl.symm).symm))
  have h₁ := hne (0, 1) (by simp) (by decide)
  have h₂ := hne (0, 2) (by simp) (by decide)
  have h₃ := hne (1, 2) (by simp) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.dist] at hcost
  dsimp only at h₁ h₂ h₃
  omega

/-! ### The reduction -/

private def oneEdge (n u v K : ℕ) : MinimumLinearArrangementInstance := (n, [(u, v)], K)

-- One edge gives a clique on six vertices, two of them joined to a seventh vertex. The size does
-- not depend on the number of vertices, and the bound is `35 + 2 + K`.
#guard bitDecode (α := RootedTreeArrangementInstance)
    (ofLinearArrangement (bitEncode (oneEdge (2 ^ 64) (2 ^ 63) 7 5))) =
  some (7, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4),
    (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (1, 6), (0, 6)], 42)
-- An undecodable bitstring, a loop and a repeated edge go to a malformed instance.
#guard bitDecode (α := RootedTreeArrangementInstance) (ofLinearArrangement [true]) = some (0, [], 0)
#guard bitDecode (α := RootedTreeArrangementInstance)
  (ofLinearArrangement (bitEncode (oneEdge 2 1 1 5))) = some (0, [], 0)
#guard bitDecode (α := RootedTreeArrangementInstance)
  (ofLinearArrangement (rawEdges [([], [false]), ([], [false, true])])) = some (0, [], 0)

-- The ends of an edge can be placed at distance `1` but not `0`.
example : rootedTreeArrangementDec (ofLinearArrangement (bitEncode (oneEdge 2 0 1 1))) = true := by
  rw [dec_ofLinearArrangement]
  simp only [minimumLinearArrangementDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [MinimumLinearArrangement.WellFormed, oneEdge], [0, 1], by decide, by decide⟩

example : rootedTreeArrangementDec (ofLinearArrangement (bitEncode (oneEdge 2 0 1 0))) = false := by
  rw [dec_ofLinearArrangement]
  simp only [minimumLinearArrangementDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, l, hl, hc⟩
  have h : l.idxOf 0 ≠ l.idxOf 1 :=
    (List.idxOf_inj (hl.mem_iff.mpr (by simp [oneEdge]))).not.mpr (by decide)
  simp only [oneEdge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.dist] at hc
  omega

example : rootedTreeArrangementDec (ofLinearArrangement [true]) = false := by
  have h : bitDecode (α := MinimumLinearArrangementInstance) [true] = none := rfl
  simp [dec_ofLinearArrangement, minimumLinearArrangementDec, h]

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

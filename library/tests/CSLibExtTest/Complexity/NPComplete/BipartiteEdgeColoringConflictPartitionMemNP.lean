/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionMemNP
meta import CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.Complexity

/-!
# BIPARTITE EDGE COLORING WITH CONFLICT PARTITION NP membership tests

The tests cover positive instances (empty graph, sparse vertex count, disjoint edges in a single
conflict class, bipartite path, noncanonical binary payload), negative instances (insufficient
colors due to shared endpoints or a shared partition label, non-bipartite triangle, zero color
bound, mismatched label count, duplicate/reversed/self-loop/out-of-range edges, undecodable bit
strings), concrete executions of `verify` on explicit witness bit strings (complete outer framing,
valid packed witnesses, endpoint-only and label-only clashes, color equal to `K`, malformed and
misaligned records, and noncanonical natural-number payloads), and verifier extraction from
`bipartiteEdgeColoringConflictPartition_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition

private def pathYes : BipartiteEdgeColoringConflictPartitionInstance :=
  ((4, [(0, 1), (1, 2), (2, 3)], 2), [0, 1, 2])

private theorem pathYes_bipartite :
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3)]).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by
    intro u v huv
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    intro he
    have hval : u.val % 2 = v.val % 2 := congrArg Fin.val he
    omega)⟩

private theorem pathYes_accepted :
    bipartiteEdgeColoringConflictPartitionDec (bitEncode pathYes) = true := by
  classical
  simp only [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [pathYes, MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed],
    pathYes_bipartite, rfl, by decide⟩, [0, 1, 0], rfl, by decide, by decide⟩

-- Two disjoint edges in the same conflict-partition class cannot share a color when `K = 1`.
private def conflictNo : BipartiteEdgeColoringConflictPartitionInstance :=
  ((4, [(0, 1), (2, 3)], 1), [7, 7])

private theorem conflictNo_rejected :
    bipartiteEdgeColoringConflictPartitionDec (bitEncode conflictNo) = false := by
  classical
  simp only [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, coloring, hlen, hbound, hconf⟩
  have hc0 : coloring.getD 0 0 < 1 := by
    rw [List.getD_eq_getElem _ _ (by simp [conflictNo] at hlen; omega)]
    exact hbound _ (List.getElem_mem _)
  have hc1 : coloring.getD 1 0 < 1 := by
    rw [List.getD_eq_getElem _ _ (by simp [conflictNo] at hlen; omega)]
    exact hbound _ (List.getElem_mem _)
  have hne := hconf 0 (by simp [conflictNo]) 1 (by simp [conflictNo]) (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  omega

-- Two disjoint edges in the same conflict-partition class succeed when `K = 2`.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((4, [(0, 1), (2, 3)], 2), [7, 7]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = true := by
  classical
  simp only [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hbip : (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (2, 3)]).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by
      intro u v huv
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at huv
      intro he
      have hval : u.val % 2 = v.val % 2 := congrArg Fin.val he
      omega)⟩
  refine ⟨⟨by simp [MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed], hbip,
    rfl, by decide⟩, [0, 1], rfl, by decide, by decide⟩

-- Empty graph with `n = 0` and `K = 1` is accepted.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((0, [], 1), []) : BipartiteEdgeColoringConflictPartitionInstance)) = true := by
  classical
  simp only [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed],
    SimpleGraph.Colorable.of_isEmpty 2, rfl, by decide⟩, [], rfl, by simp, by simp⟩

-- Sparse huge `n = 2 ^ 100` and huge `K = 2 ^ 100` with one edge is accepted.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((2 ^ 100, [(0, 1)], 2 ^ 100), [42]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = true := by
  classical
  simp only [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hbip : (Cslib.Complexity.Karp.edgeGraph (2 ^ 100) [(0, 1)]).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by
      intro u v huv
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at huv
      intro he
      have hval : u.val % 2 = v.val % 2 := congrArg Fin.val he
      omega)⟩
  refine ⟨⟨by simp [MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed], hbip,
    rfl, Nat.pow_pos (by decide)⟩, [0], rfl, by simp, ?_⟩
  intro a ha b hb hab
  simp only [List.length_cons, List.length_nil] at ha hb
  omega

-- Noncanonical binary payload for `n` (`[false, false]` decodes to `4`) is accepted.
example : bipartiteEdgeColoringConflictPartitionDec
    (delimit (delimit [false, false] ++ bitEncode (([(0, 1), (1, 2), (2, 3)], 2) :
      List (ℕ × ℕ) × ℕ)) ++ bitEncode ([0, 1, 2] : List ℕ)) = true := by
  classical
  have hd : bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance)
      (delimit (delimit [false, false] ++ bitEncode (([(0, 1), (1, 2), (2, 3)], 2) :
        List (ℕ × ℕ) × ℕ)) ++ bitEncode ([0, 1, 2] : List ℕ)) = some pathYes := rfl
  rw [bipartiteEdgeColoringConflictPartitionDec, hd]
  simpa [bipartiteEdgeColoringConflictPartitionDec] using pathYes_accepted

-- A triangle is not bipartite, hence rejected even with `K = 3`.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((3, [(0, 1), (1, 2), (0, 2)], 3), [0, 1, 2]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp only [bipartiteEdgeColoringConflictPartitionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨⟨-, ⟨c⟩, -, -⟩, -⟩
  have h01 : c 0 ≠ c 1 := c.valid (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h12 : c 1 ≠ c 2 := c.valid (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h02 : c 0 ≠ c 2 := c.valid (by simp [Cslib.Complexity.Karp.edgeGraph])
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  omega

-- `K = 0` violates positivity even on an edgeless graph.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((0, [], 0), []) : BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp [bipartiteEdgeColoringConflictPartitionDec, WellFormed]

-- Mismatched partition-label length makes the instance malformed.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((2, [(0, 1)], 1), [0, 1]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp [bipartiteEdgeColoringConflictPartitionDec, WellFormed]

-- Out-of-range vertex, self-loop, duplicate edge, and reversed edge are malformed.
example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((2, [(0, 2)], 1), [0]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp [bipartiteEdgeColoringConflictPartitionDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed]

example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((2, [(0, 0)], 1), [0]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp [bipartiteEdgeColoringConflictPartitionDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed]

example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((2, [(0, 1), (0, 1)], 2), [0, 1]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp [bipartiteEdgeColoringConflictPartitionDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed]

example : bipartiteEdgeColoringConflictPartitionDec
    (bitEncode (((2, [(0, 1), (1, 0)], 2), [0, 1]) :
      BipartiteEdgeColoringConflictPartitionInstance)) = false := by
  classical
  simp [bipartiteEdgeColoringConflictPartitionDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.EdgeColoring.WellFormed]

-- Undecodable bit strings are rejected.
example : bipartiteEdgeColoringConflictPartitionDec [] = false := by
  have hd : bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) [] = none := rfl
  simp [bipartiteEdgeColoringConflictPartitionDec, hd]

example : bipartiteEdgeColoringConflictPartitionDec [true] = false := by
  have hd : bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) [true] = none := rfl
  simp [bipartiteEdgeColoringConflictPartitionDec, hd]

-- Concrete verifier tests on explicit bit strings.

private abbrev packWitness (w₁ : List (ℕ × ℕ)) (w₂ : List EdgeRec) : List Bool :=
  delimit (bitEncode w₁) ++ bitEncode w₂

private abbrev rawRec (u v l c : List Bool) : List Bool :=
  delimit (delimit u ++ v) ++ (delimit l ++ c)

private abbrev emptyYes : BipartiteEdgeColoringConflictPartitionInstance :=
  ((0, [], 1), [])

-- Complete outer framing on an edgeless yes-instance: `[false]` (`delimit [] ++ []`) passes,
-- while unframed `[]` and incomplete `[true]` are rejected.
example : verify (bitEncode emptyYes, [false]) = true := by decide
example : verify (bitEncode emptyYes, []) = false := by decide
example : verify (bitEncode emptyYes, [true]) = false := by decide

-- Valid packed witnesses for `pathYes` and a disjoint-edge same-label instance pass.
private abbrev pathYesInst : BipartiteEdgeColoringConflictPartitionInstance :=
  ((4, [(0, 1), (1, 2), (2, 3)], 2), [0, 1, 2])
private abbrev pathW₁ : List (ℕ × ℕ) := [(0, 1), (1, 0), (0, 1)]
private abbrev pathW₂ : List EdgeRec := [((0, 1), (0, 0)), ((1, 2), (1, 1)), ((2, 3), (2, 0))]

#guard verify (bitEncode pathYesInst, packWitness pathW₁ pathW₂)

private abbrev conflictYes : BipartiteEdgeColoringConflictPartitionInstance :=
  ((4, [(0, 1), (2, 3)], 2), [7, 7])

#guard verify (bitEncode conflictYes,
  packWitness [(0, 1), (0, 1)] [((0, 1), (7, 0)), ((2, 3), (7, 1))])

-- Endpoint-only clash with different labels: rejected with equal colors, accepted with distinct
-- colors.
private abbrev sharedEndpointInst : BipartiteEdgeColoringConflictPartitionInstance :=
  ((3, [(0, 1), (1, 2)], 2), [0, 1])

#guard !verify (bitEncode sharedEndpointInst,
  packWitness [(0, 1), (1, 0)] [((0, 1), (0, 0)), ((1, 2), (1, 0))])

#guard verify (bitEncode sharedEndpointInst,
  packWitness [(0, 1), (1, 0)] [((0, 1), (0, 0)), ((1, 2), (1, 1))])

-- Label-only clash on disjoint edges: rejected when both edges carry color `0`.
#guard !verify (bitEncode conflictYes,
  packWitness [(0, 1), (0, 1)] [((0, 1), (7, 0)), ((2, 3), (7, 0))])

-- Color equal to `K` (`2` when `K = 2`) is rejected; color `1 < 2` is accepted.
private abbrev singleEdgeK2 : BipartiteEdgeColoringConflictPartitionInstance :=
  ((2, [(0, 1)], 2), [0])

#guard !verify (bitEncode singleEdgeK2,
  packWitness [(0, 1)] [((0, 1), (0, 2))])

#guard verify (bitEncode singleEdgeK2,
  packWitness [(0, 1)] [((0, 1), (0, 1))])

-- Malformed record bytes: unclosed frame after `w₁`, and a frame whose payload fails to decode as
-- `EdgeRec`.
#guard !verify (bitEncode pathYesInst, delimit (bitEncode pathW₁) ++ [true])

#guard !verify (bitEncode singleEdgeK2,
  delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ delimit [false])

-- Misaligned records: too few records, wrong edge order, and wrong partition label.
#guard !verify (bitEncode pathYesInst,
  packWitness pathW₁ [((0, 1), (0, 0)), ((1, 2), (1, 1))])

#guard !verify (bitEncode sharedEndpointInst,
  packWitness [(0, 1), (1, 0)] [((1, 0), (0, 0)), ((1, 2), (1, 1))])

#guard !verify (bitEncode conflictYes,
  packWitness [(0, 1), (0, 1)] [((0, 1), (7, 0)), ((2, 3), (8, 0))])

-- Invalid 2-coloring first component with an otherwise valid record list is rejected.
#guard !verify (bitEncode singleEdgeK2,
  packWitness [(0, 0)] [((0, 1), (0, 0))])

-- Noncanonical natural payloads (`[false]` decodes to `2`, `[false, false]` to `4`, `[true, false]`
-- to `5`) are compared by decoded value rather than raw bit equality.
private abbrev noncanonInst : List Bool :=
  delimit (delimit [false, false] ++ bitEncode (([(0, 1), (1, 2)], 3) : List (ℕ × ℕ) × ℕ)) ++
    bitEncode ([2, 5] : List ℕ)

private abbrev noncanonGoodW₂ : List Bool :=
  delimit (rawRec (bitEncode (0 : ℕ)) (bitEncode (1 : ℕ)) [false] (bitEncode (0 : ℕ))) ++
  delimit (rawRec (bitEncode (1 : ℕ)) [false] [true, false] [false])

#guard verify (noncanonInst,
  delimit (bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) ++ noncanonGoodW₂)

-- Canonical `2` (`[false, true]`) and noncanonical `2` (`[false]`) clash as colors on incident
-- edges with different labels.
private abbrev noncanonColorClashW₂ : List Bool :=
  delimit (rawRec (bitEncode (0 : ℕ)) (bitEncode (1 : ℕ)) [false] (bitEncode (2 : ℕ))) ++
  delimit (rawRec (bitEncode (1 : ℕ)) [false] [true, false] [false])

#guard !verify (noncanonInst,
  delimit (bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) ++ noncanonColorClashW₂)

-- Canonical `2` and noncanonical `2` clash as partition labels on disjoint edges with equal color.
private abbrev label2Inst : BipartiteEdgeColoringConflictPartitionInstance :=
  ((4, [(0, 1), (2, 3)], 2), [2, 2])

private abbrev noncanonLabelClashW₂ : List Bool :=
  delimit (rawRec (bitEncode (0 : ℕ)) (bitEncode (1 : ℕ)) (bitEncode (2 : ℕ))
    (bitEncode (0 : ℕ))) ++
  delimit (rawRec (bitEncode (2 : ℕ)) (bitEncode (3 : ℕ)) [false] (bitEncode (0 : ℕ)))

#guard !verify (bitEncode label2Inst,
  delimit (bitEncode ([(0, 1), (0, 1)] : List (ℕ × ℕ))) ++ noncanonLabelClashW₂)

-- Noncanonical color `[false]` (decoding to `2 = K`) fails the `< K` check when `K = 2`.
#guard !verify (bitEncode singleEdgeK2,
  delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++
    delimit (rawRec (bitEncode (0 : ℕ)) (bitEncode (1 : ℕ)) (bitEncode (0 : ℕ)) [false]))

-- Extract the polynomial-time verifier guaranteed by NP membership.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode pathYes).length ∧
      R (bitEncode pathYes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode conflictNo).length →
      R (bitEncode conflictNo, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := bipartiteEdgeColoringConflictPartition_mem_NP
  refine ⟨p, R, hR, (h _).mp pathYes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode conflictNo, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [conflictNo_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionMemNP

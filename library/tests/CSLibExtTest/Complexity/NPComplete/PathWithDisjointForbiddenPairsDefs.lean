/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathWithDisjointForbiddenPairsDefs

namespace MetaMathlibExt.Complexity.NPComplete.PathWithDisjointForbiddenPairs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathWithForbiddenPairs.PathWithForbiddenPairsInstance) :
    pathWithDisjointForbiddenPairsDec (bitEncode i) = true ↔
      WellFormed i ∧ PathWithForbiddenPairs.PathWithForbiddenPairsFeasible i := by
  simp [pathWithDisjointForbiddenPairsDec, bitDecode_bitEncode]

/-- When every arc goes from a smaller to a larger vertex, a nonempty chain of arcs does too. -/
private theorem lt_of_transGen {A : List (ℕ × ℕ)} (h : ∀ a ∈ A, a.1 < a.2) {u v : ℕ}
    (huv : Relation.TransGen (fun u w => (u, w) ∈ A) u v) : u < v := by
  induction huv with
  | single h' => exact h _ h'
  | tail _ h' ih => exact ih.trans (h _ h')

/-- A vertex has at most as many in- or out-neighbours as there are arcs. -/
private theorem degree_le_length (n : ℕ) (A : List (ℕ × ℕ)) (v : ℕ) :
    ((Finset.range n).filter fun u => (u, v) ∈ A).card ≤ A.length ∧
      ((Finset.range n).filter fun w => (v, w) ∈ A).card ≤ A.length := by
  constructor
  · refine ((Finset.card_le_card fun u hu => ?_).trans
      (List.toFinset_card_le (A.map Prod.fst))).trans (by simp)
    simp only [Finset.mem_filter] at hu
    simpa using ⟨v, hu.2⟩
  · refine ((Finset.card_le_card fun w hw => ?_).trans
      (List.toFinset_card_le (A.map Prod.snd))).trans (by simp)
    simp only [Finset.mem_filter] at hw
    simpa using ⟨v, hw.2⟩

/-- The path `0 → 1 → 2` with forbidden pairs `C`. -/
private abbrev p3 (C : List (ℕ × ℕ)) : PathWithForbiddenPairs.PathWithForbiddenPairsInstance :=
  (3, [(0, 1), (1, 2)], 0, 2, C)

/-- The path `0, 1, 2` follows the arcs and meets every pair whose two ends are equal. -/
private theorem p3_feasible (C : List (ℕ × ℕ))
    (hC : ∀ c ∈ C, c.1 ∈ [0, 1, 2] → c.2 ∈ [0, 1, 2] → c.1 = c.2) :
    PathWithForbiddenPairs.PathWithForbiddenPairsFeasible (p3 C) :=
  ⟨[0, 1, 2], rfl, rfl, by simp, by decide, hC⟩

/-- Every path from `0` to `2` contains both ends, so the pair `(0, 2)` cannot be avoided. -/
private theorem p3_not_feasible :
    ¬ PathWithForbiddenPairs.PathWithForbiddenPairsFeasible (p3 [(0, 2)]) := by
  rintro ⟨p, hs, ht, -, -, hc⟩
  have h0 : 0 ∈ p := List.mem_of_mem_head? hs
  have h2 : 2 ∈ p := List.mem_of_mem_getLast? ht
  exact absurd (hc (0, 2) (by simp) h0 h2) (by decide)

/-- The path `0 → 1 → 2` has no directed cycle and every vertex has at most two in- and two
out-neighbours. -/
private theorem p3_shape (C : List (ℕ × ℕ)) :
    (∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ (p3 C).2.1) v v) ∧
      ∀ v, ((Finset.range (p3 C).1).filter fun u => (u, v) ∈ (p3 C).2.1).card ≤ 2 ∧
        ((Finset.range (p3 C).1).filter fun w => (v, w) ∈ (p3 C).2.1).card ≤ 2 :=
  ⟨fun v h => lt_irrefl v (lt_of_transGen
    (show ∀ a ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)), a.1 < a.2 by decide) h),
    fun v => degree_le_length _ _ v⟩

/-- With no forbidden pair, the path `0, 1, 2` is accepted. -/
example : pathWithDisjointForbiddenPairsDec (bitEncode (p3 [])) = true := by
  have hw : WellFormed (p3 []) :=
    ⟨by unfold PathWithForbiddenPairs.WellFormed; decide, p3_shape [] |>.1, p3_shape [] |>.2,
        by decide⟩
  simp [pathWithDisjointForbiddenPairsDec, bitDecode_bitEncode, hw, p3_feasible [] (by simp)]

/-- Forbidding the pair `(0, 2)` of the two ends rejects the well-formed instance. -/
example :
    WellFormed (p3 [(0, 2)]) ∧ pathWithDisjointForbiddenPairsDec (bitEncode (p3 [(0,
        2)])) = false :=
  ⟨⟨by unfold PathWithForbiddenPairs.WellFormed; decide, p3_shape _ |>.1, p3_shape _ |>.2,
      by decide⟩,
    by simp [pathWithDisjointForbiddenPairsDec, bitDecode_bitEncode, p3_not_feasible]⟩

/-- A directed cycle is malformed, although the path `0, 1` is feasible. -/
example : PathWithForbiddenPairs.PathWithForbiddenPairsFeasible
      ((2, [(0, 1), (1, 0)], 0, 1, []) : PathWithForbiddenPairs.PathWithForbiddenPairsInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 0, 1, []) :
      PathWithForbiddenPairs.PathWithForbiddenPairsInstance) :=
  ⟨⟨[0, 1], rfl, rfl, by simp, by decide, by simp⟩,
    fun h => h.2.1 0 (.tail (b := 1) (.single (by simp)) (by simp))⟩

/-- Vertex `0` with three out-neighbours is malformed, although the path `0, 1` is feasible. -/
example : PathWithForbiddenPairs.PathWithForbiddenPairsFeasible
      ((4, [(0, 1), (0, 2), (0, 3)], 0, 1, []) :
        PathWithForbiddenPairs.PathWithForbiddenPairsInstance) ∧
    ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)], 0, 1, []) :
      PathWithForbiddenPairs.PathWithForbiddenPairsInstance) :=
  ⟨⟨[0, 1], rfl, rfl, by simp, by decide, by simp⟩, fun h => absurd (h.2.2.1 0).2 (by decide)⟩

/-- Forbidden pairs must be disjoint: the pairs `(0, 2)` and `(2, 1)` share vertex `2`, so the
instance is malformed, although the path `0, 1` avoids both pairs. -/
example : PathWithForbiddenPairs.PathWithForbiddenPairsFeasible
      ((3, [(0, 1), (1, 2)], 0, 1, [(0, 2), (2, 1)]) :
        PathWithForbiddenPairs.PathWithForbiddenPairsInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 2)], 0, 1, [(0, 2), (2, 1)]) :
      PathWithForbiddenPairs.PathWithForbiddenPairsInstance) :=
  ⟨⟨[0, 1], rfl, rfl, by simp, by decide, by decide⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathWithDisjointForbiddenPairsDec [true] = false := by
  have h :
      bitDecode
        (α := PathWithForbiddenPairs.PathWithForbiddenPairsInstance) [true] = none := rfl
  simp [pathWithDisjointForbiddenPairsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathWithDisjointForbiddenPairs

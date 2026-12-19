/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WitnessEdgeHexagonsMemNP
import Mathlib.Tactic.IntervalCases

/-!
# WITNESS PUZZLES WITH EDGE HEXAGONS NP membership tests

The tests cover seven inputs and check the polynomial-time verifier given by
`witnessEdgeHexagons_mem_NP` on all seven:

1. `oneHex`: a `2 × 2` grid with start `(0, 0)`, end `(0, 1)`, and a single horizontal hexagon on
   that edge (accepted).
2. `zeroStep`: a `2 × 2` grid with mark `3` (both start and end) at `(0, 0)` and no hexagons,
   solved by a zero-step path (accepted).
3. `fourHex`: a `2 × 2` grid with start `(0, 0)`, end `(0, 1)`, and all four grid edges carrying
   hexagons, impossible for any simple path on four vertices (rejected).
4. `interiorEnd`: a `3 × 3` grid with an end cap at the interior vertex `(1, 1)` (malformed,
   rejected).
5. `[]` and `[true]`: empty and truncated bit strings that fail decoding (rejected).
6. `oneHexRaw`: a noncanonical encoding of `oneHex` with mark `2` encoded as `[false]` instead of
   `[false, true]` (checked unequal to `bitEncode oneHex`, and accepted).
7. Extraction of the polynomial-time verifier `(p, R)` from `witnessEdgeHexagons_mem_NP`, checking
   that it accepts a short certificate on `bitEncode oneHex`, `bitEncode zeroStep`, and `oneHexRaw`,
   and rejects every short certificate on `bitEncode fourHex`, `bitEncode interiorEnd`, `[]`, and
   `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.WitnessEdgeHexagonsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.WitnessEdgeHexagons

-- A `2 × 2` grid with start `(0, 0)`, end `(0, 1)` and one horizontal hexagon on that edge.
private def oneHex : WitnessEdgeHexagonsInstance :=
  ([[1, 2], [0, 0]], [[true], [false]], [[false, false]])

private theorem oneHex_accepted : witnessEdgeHexagonsDec (bitEncode oneHex) = true := by
  simp only [witnessEdgeHexagonsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold oneHex WellFormed IsStart IsEnd; decide, ?_⟩
  have hadj : (gridGraph oneHex).Adj (⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩)
      (⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩) := by
    simp [oneHex, gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  refine ⟨_, _, Or.inl rfl, Or.inl rfl, .cons hadj .nil,
    SimpleGraph.Walk.IsPath.cons .nil (by simp [Fin.ext_iff]), fun u v h => ?_⟩
  rcases h with ⟨hr, hc, hh⟩ | ⟨hc, hr, hv⟩
  · obtain ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ := u
    obtain ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩ := v
    have hr₁' : r₁ < 2 := hr₁
    have hc₁' : c₁ < 2 := hc₁
    have hr₂' : r₂ < 2 := hr₂
    have hc₂' : c₂ < 2 := hc₂
    interval_cases r₁ <;> interval_cases c₁ <;> interval_cases r₂ <;> interval_cases c₂ <;>
      simp [oneHex] at hr hc hh
    exact List.mem_cons_self
  · exfalso
    obtain ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ := u
    have hr₁' : r₁ < 2 := hr₁
    have hc₁' : c₁ < 2 := hc₁
    interval_cases r₁ <;> interval_cases c₁ <;> simp [oneHex] at hv

-- A `2 × 2` grid with mark `3` (both start and end) at `(0, 0)` and no hexagons.
private def zeroStep : WitnessEdgeHexagonsInstance :=
  ([[3, 0], [0, 0]], [[false], [false]], [[false, false]])

private theorem zeroStep_accepted : witnessEdgeHexagonsDec (bitEncode zeroStep) = true := by
  simp only [witnessEdgeHexagonsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold zeroStep WellFormed IsStart IsEnd; decide, ?_⟩
  refine ⟨(⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩),
    (⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩),
    Or.inr rfl, Or.inr rfl, .nil, SimpleGraph.Walk.IsPath.nil, fun u v h => ?_⟩
  exfalso
  rcases h with ⟨-, -, hh⟩ | ⟨-, -, hv⟩ <;>
  · obtain ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ := u
    have hr₁' : r₁ < 2 := hr₁
    have hc₁' : c₁ < 2 := hc₁
    interval_cases r₁ <;> interval_cases c₁ <;> simp [zeroStep] at *

-- A `2 × 2` grid where all four edges carry hexagons: any simple path on 4 vertices has at most 3
-- edges, so no simple path can cover all 4 hexagon edges.
private def fourHex : WitnessEdgeHexagonsInstance :=
  ([[1, 2], [0, 0]], [[true], [true]], [[true, true]])

private theorem fourHex_rejected : witnessEdgeHexagonsDec (bitEncode fourHex) = false := by
  simp only [witnessEdgeHexagonsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, t, -, -, p, hp, hcover⟩
  let v00 : Vertex fourHex := (⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.zero_lt_two⟩)
  let v01 : Vertex fourHex := (⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩)
  let v10 : Vertex fourHex := (⟨1, Nat.one_lt_two⟩, ⟨0, Nat.zero_lt_two⟩)
  let v11 : Vertex fourHex := (⟨1, Nat.one_lt_two⟩, ⟨1, Nat.one_lt_two⟩)
  have h1 : s(v00, v01) ∈ p.edges := hcover v00 v01 (Or.inl ⟨rfl, rfl, rfl⟩)
  have h2 : s(v10, v11) ∈ p.edges := hcover v10 v11 (Or.inl ⟨rfl, rfl, rfl⟩)
  have h3 : s(v00, v10) ∈ p.edges := hcover v00 v10 (Or.inr ⟨rfl, rfl, rfl⟩)
  have h4 : s(v01, v11) ∈ p.edges := hcover v01 v11 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hsub : ({s(v00, v01), s(v10, v11), s(v00, v10), s(v01, v11)} :
      Finset (Sym2 (Vertex fourHex))) ⊆ p.edges.toFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
  have hcard4 : ({s(v00, v01), s(v10, v11), s(v00, v10), s(v01, v11)} :
      Finset (Sym2 (Vertex fourHex))).card = 4 := by decide
  have hle_edges : 4 ≤ p.edges.length := by
    calc 4 = ({s(v00, v01), s(v10, v11), s(v00, v10), s(v01, v11)} :
          Finset (Sym2 (Vertex fourHex))).card := hcard4.symm
      _ ≤ p.edges.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.edges.length := List.toFinset_card_le _
  have hsup_le : p.support.length ≤ 4 := by
    have hnd := hp.support_nodup
    have hle : p.support.length ≤ Fintype.card (Vertex fourHex) := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ _
    have hc : Fintype.card (Vertex fourHex) = 4 := by decide
    omega
  have hlen : p.support.length = p.edges.length + 1 := by
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_edges]
  omega

-- A `3 × 3` grid with an end cap at the interior vertex `(1, 1)` is malformed.
private def interiorEnd : WitnessEdgeHexagonsInstance :=
  ([[1, 0, 0], [0, 2, 0], [0, 0, 0]],
    [[false, false], [false, false], [false, false]],
    [[false, false, false], [false, false, false]])

private theorem interiorEnd_rejected : witnessEdgeHexagonsDec (bitEncode interiorEnd) = false := by
  simp only [witnessEdgeHexagonsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have h := hw.2.2.2.2.2.2.2.1 (⟨1, by decide⟩, ⟨1, by decide⟩) (Or.inl rfl)
  simp [interiorEnd, rows, cols] at h

-- Empty and truncated bit strings fail decoding and are rejected.
private theorem empty_rejected : witnessEdgeHexagonsDec [] = false := by
  have h : bitDecode (α := WitnessEdgeHexagonsInstance) [] = none := rfl
  simp [witnessEdgeHexagonsDec, h]

private theorem truncated_rejected : witnessEdgeHexagonsDec [true] = false := by
  have h : bitDecode (α := WitnessEdgeHexagonsInstance) [true] = none := rfl
  simp [witnessEdgeHexagonsDec, h]

-- A noncanonical encoding of `oneHex`: mark `2` at `(0, 1)` is written `[false]` instead of its
-- canonical binary code `[false, true]`.
private def oneHexRaw : List Bool :=
  delimit (delimit (delimit (bitEncode (1 : ℕ)) ++ delimit [false]) ++
      delimit (bitEncode ([0, 0] : List ℕ))) ++
    (delimit (bitEncode ([[true], [false]] : List (List Bool))) ++
      bitEncode ([[false, false]] : List (List Bool)))

example : oneHexRaw ≠ bitEncode oneHex := by decide

private theorem oneHexRaw_accepted : witnessEdgeHexagonsDec oneHexRaw = true := by
  have hd : bitDecode (α := WitnessEdgeHexagonsInstance) oneHexRaw = some oneHex := by decide
  rw [← oneHex_accepted]
  simp only [witnessEdgeHexagonsDec, hd, bitDecode_bitEncode]

-- Extract the polynomial-time verifier from `witnessEdgeHexagons_mem_NP` and check all seven
-- inputs.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode oneHex).length ∧
      R (bitEncode oneHex, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode zeroStep).length ∧
      R (bitEncode zeroStep, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval oneHexRaw.length ∧
      R (oneHexRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode fourHex).length →
      R (bitEncode fourHex, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode interiorEnd).length →
      R (bitEncode interiorEnd, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length →
      R ([], w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval [true].length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := witnessEdgeHexagons_mem_NP
  have reject : ∀ x, witnessEdgeHexagonsDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp oneHex_accepted, (h _).mp zeroStep_accepted,
    (h _).mp oneHexRaw_accepted, reject _ fourHex_rejected, reject _ interiorEnd_rejected,
    reject _ empty_rejected, reject _ truncated_rejected⟩

end CSLibExtTest.Complexity.NPComplete.WitnessEdgeHexagonsMemNP

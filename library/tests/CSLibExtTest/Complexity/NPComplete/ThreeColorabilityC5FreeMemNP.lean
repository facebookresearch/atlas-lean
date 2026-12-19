/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC5FreeMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# 3-COLORABILITY OF C5-FREE GRAPHS belongs to NP: tests

Tests covering:
* `threeColorabilityC5Free_mem_NP` in the form stated for the problem;
* acceptance of the empty graph `(0, [], 3)`, ten isolated vertices `(10, [], 3)`, the triangle
  `(3, [(0, 1), (0, 2), (1, 2)], 3)`, the 4-cycle `(4, [(0, 1), (1, 2), (2, 3), (3, 0)], 3)`, and
  a chorded 5-cycle `(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)], 3)`;
* rejection of the 3-colorable induced 5-cycle `(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3)`,
  an induced 5-cycle with reversed edge orientations and an extra vertex
  `(6, [(1, 0), (1, 2), (3, 2), (4, 3), (4, 0), (0, 5)], 3)`, the well-formed complete graph
  `K_4` with `K = 3`, wrong color bounds `K = 4` (on the triangle) and `K = 0` (on the empty
  graph), malformed edge lists (self-loop, reversed duplicate edge, and out-of-range vertex), a
  non-canonical binary encoding of an induced 5-cycle where vertex `2` is written in two ways, and
  undecodable bitstrings `[]` and `[true]`;
* the polynomial-time verifier provided by `threeColorabilityC5Free_mem_NP` accepting a bounded
  certificate on the chorded 5-cycle and rejecting every bounded certificate on the induced 5-cycle,
  on `K_4`, on the non-canonical induced 5-cycle, and on `[true]`;
* `#print axioms threeColorabilityC5Free_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC5FreeMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free

-- The theorem in the form stated for the problem.
example : threeColorabilityC5FreeDec ∈ Cslib.Complexity.NP :=
  threeColorabilityC5Free_mem_NP

private theorem not_indContained_of_card {a b : ℕ} (hab : b < a) (H : SimpleGraph (Fin a))
    (G : SimpleGraph (Fin b)) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp at h
  omega

-- Degenerate: the empty graph `(0, [], 3)` is well formed and 3-colorable.
example : threeColorabilityC5FreeDec (bitEncode ((0, [], 3) : GraphColoringInstance)) = true := by
  have hw : WellFormed (0, [], 3) :=
    ⟨⟨⟨by decide, by simp⟩, by decide, not_indContained_of_card (by decide) _ _⟩, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible (0, [], 3) :=
    ⟨SimpleGraph.Coloring.mk Fin.elim0 fun {u} => u.elim0⟩
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw, hf]

-- Degenerate: ten isolated vertices `(10, [], 3)` (more than 5 vertices, no edges).
example : threeColorabilityC5FreeDec (bitEncode ((10, [], 3) : GraphColoringInstance)) = true := by
  have hnc5 : ¬ (SimpleGraph.cycleGraph 5).IsIndContained (Graph (10, [], 3)) := by
    rintro ⟨f⟩
    have hadj : (Graph (10, [], 3)).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
  have hw : WellFormed (10, [], 3) := ⟨⟨⟨by decide, by simp⟩, by decide, hnc5⟩, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible (10, [], 3) :=
    ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 3)) fun {u v} h => by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h⟩
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw, hf]

private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (0, 2), (1, 2)], K)

-- The triangle with 3 colors is accepted.
example : threeColorabilityC5FreeDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) :=
    ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide,
      not_indContained_of_card (by decide) _ _⟩, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
    (Graph (triangle 3)).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw, hf]

private abbrev square : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 3)

-- The 4-cycle with 3 colors is accepted.
example : threeColorabilityC5FreeDec (bitEncode square) = true := by
  have hw : WellFormed square :=
    ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide,
      not_indContained_of_card (by decide) _ _⟩, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible square := by
    refine ⟨SimpleGraph.Coloring.mk (![0, 1, 0, 1] : Fin 4 → Fin 3) fun {u v} h => ?_⟩
    simp only [square, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw, hf]

private abbrev chordedC5 : GraphColoringInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)], 3)

-- A 5-cycle with a chord `(0, 2)` has 6 edges on 5 vertices so it cannot contain an induced `C_5`
-- (every embedding `Fin 5 ↪ Fin 5` is surjective, and `C_5` has only 5 edges); it is 3-colorable.
private theorem chordedC5_accepted : threeColorabilityC5FreeDec (bitEncode chordedC5) = true := by
  have hnc5 : ¬ (SimpleGraph.cycleGraph 5).IsIndContained (Graph chordedC5) := by
    rintro ⟨f⟩
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
    obtain ⟨a, ha⟩ := hsurj 0
    obtain ⟨b, hb⟩ := hsurj 1
    obtain ⟨c, hc⟩ := hsurj 2
    have h01 : (SimpleGraph.cycleGraph 5).Adj a b := f.map_rel_iff.mp (by
      rw [ha, hb]; simp [chordedC5, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj])
    have h12 : (SimpleGraph.cycleGraph 5).Adj b c := f.map_rel_iff.mp (by
      rw [hb, hc]; simp [chordedC5, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj])
    have h02 : (SimpleGraph.cycleGraph 5).Adj a c := f.map_rel_iff.mp (by
      rw [ha, hc]; simp [chordedC5, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj])
    have htri : ∀ a b c : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
        (SimpleGraph.cycleGraph 5).Adj b c → ¬ (SimpleGraph.cycleGraph 5).Adj a c := by
      decide
    exact htri a b c h01 h12 h02
  have hw : WellFormed chordedC5 :=
    ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, hnc5⟩, rfl⟩
  have hf : GraphColoring.GraphColoringFeasible chordedC5 := by
    refine ⟨SimpleGraph.Coloring.mk (![0, 1, 2, 0, 1] : Fin 5 → Fin 3) fun {u v} h => ?_⟩
    simp only [chordedC5, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw, hf]

example : threeColorabilityC5FreeDec (bitEncode chordedC5) = true := chordedC5_accepted

private abbrev pentagon : GraphColoringInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3)

private theorem pentagon_graph : Graph pentagon = SimpleGraph.cycleGraph 5 := by
  ext u v
  simp only [pentagon, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

-- The induced 5-cycle is 3-colorable, but rejected because it is not `C_5`-free.
private theorem pentagon_rejected : threeColorabilityC5FreeDec (bitEncode pentagon) = false := by
  have hw : ¬ WellFormed pentagon := fun h => h.1.2.2 (by rw [pentagon_graph])
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

example : GraphColoring.GraphColoringFeasible pentagon ∧
    threeColorabilityC5FreeDec (bitEncode pentagon) = false := by
  refine ⟨⟨SimpleGraph.Coloring.mk (![0, 1, 0, 1, 2] : Fin 5 → Fin 3) fun {u v} h => ?_⟩,
    pentagon_rejected⟩
  rw [pentagon_graph, SimpleGraph.cycleGraph_adj] at h
  revert u v h
  decide

private abbrev pentagonWithTail : GraphColoringInstance :=
  (6, [(1, 0), (1, 2), (3, 2), (4, 3), (4, 0), (0, 5)], 3)

-- An induced 5-cycle with reversed edge orientations and an extra vertex is rejected.
example : threeColorabilityC5FreeDec (bitEncode pentagonWithTail) = false := by
  have hc5 : (SimpleGraph.cycleGraph 5).IsIndContained (Graph pentagonWithTail) := by
    refine ⟨⟨⟨fun k : Fin 5 => ⟨k.val, by dsimp only [pentagonWithTail]; omega⟩,
      fun a b h => Fin.ext (by simpa using h)⟩, ?_⟩⟩
    intro a b
    simp only [pentagonWithTail, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.cycleGraph_adj]
    fin_cases a <;> fin_cases b <;> decide
  have hw : ¬ WellFormed pentagonWithTail := fun h => h.1.2.2 hc5
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

-- `K_4` is `C_5`-free, but needs 4 colors, so it is rejected.
private theorem k4_rejected : threeColorabilityC5FreeDec (bitEncode k4) = false := by
  have hf : ¬ GraphColoring.GraphColoringFeasible k4 := by
    rintro ⟨c⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    have hadj : (Graph k4).Adj a b := by
      simp only [k4, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases a <;> fin_cases b <;> simp_all
    exact c.valid hadj he
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hf]

example : WellFormed k4 ∧ threeColorabilityC5FreeDec (bitEncode k4) = false :=
  ⟨⟨⟨by unfold GraphColoring.WellFormed; decide, by decide,
    not_indContained_of_card (by decide) _ _⟩, rfl⟩, k4_rejected⟩

-- Wrong color bounds `K = 4` and `K = 0` are rejected.
example : threeColorabilityC5FreeDec (bitEncode (triangle 4)) = false := by
  have hw : ¬ WellFormed (triangle 4) := fun h => absurd h.2 (by decide)
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

example : threeColorabilityC5FreeDec (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed (0, [], 0) := fun h => absurd h.2 (by decide)
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

-- Malformed edge lists: self-loop, reversed duplicate edge, and out-of-range vertex.
example : threeColorabilityC5FreeDec (bitEncode ((2, [(0, 0)], 3) : GraphColoringInstance)) =
    false := by
  have hw : ¬ WellFormed (2, [(0, 0)], 3) := fun h => by
    have := h.1.1.2 (0, 0) (by simp)
    omega
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

example : threeColorabilityC5FreeDec
    (bitEncode ((2, [(0, 1), (1, 0)], 3) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed (2, [(0, 1), (1, 0)], 3) := fun h => by
    have := h.1.1.2 (0, 1) (by simp)
    exact this.2.2.2 (by simp)
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

example : threeColorabilityC5FreeDec (bitEncode ((2, [(0, 2)], 3) : GraphColoringInstance)) =
    false := by
  have hw : ¬ WellFormed (2, [(0, 2)], 3) := fun h => by
    have := h.1.1.2 (0, 2) (by simp)
    omega
  simp [threeColorabilityC5FreeDec, bitDecode_bitEncode, hw]

-- Non-canonical binary encoding of `pentagon`: vertex `2` is encoded canonically as `[false, true]`
-- in `(1, 2)` and non-canonically as `[false]` in `(2, 3)`.
private def rawNonCanonPentagon : List Bool :=
  delimit (encodeNat 5) ++
    delimit (delimit (delimit (encodeNat 0) ++ encodeNat 1) ++
      delimit (delimit (encodeNat 1) ++ [false, true]) ++
      delimit (delimit [false] ++ encodeNat 3) ++
      delimit (delimit (encodeNat 3) ++ encodeNat 4) ++
      delimit (delimit (encodeNat 4) ++ encodeNat 0)) ++
    encodeNat 3

private theorem decode_rawNonCanonPentagon :
    bitDecode (α := GraphColoringInstance) rawNonCanonPentagon = some pentagon := by
  decide +kernel

private theorem rawNonCanonPentagon_rejected :
    threeColorabilityC5FreeDec rawNonCanonPentagon = false := by
  have hw : ¬ WellFormed pentagon := fun h => h.1.2.2 (by rw [pentagon_graph])
  simp [threeColorabilityC5FreeDec, decode_rawNonCanonPentagon, hw]

example : threeColorabilityC5FreeDec rawNonCanonPentagon = false := rawNonCanonPentagon_rejected

-- Undecodable bitstrings `[]` and `[true]` are rejected.
example : threeColorabilityC5FreeDec [] = false := by
  have h : bitDecode (α := GraphColoringInstance) [] = none := rfl
  simp [threeColorabilityC5FreeDec, h]

private theorem malformed_rejected : threeColorabilityC5FreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityC5FreeDec, h]

example : threeColorabilityC5FreeDec [true] = false := malformed_rejected

-- The verifier provided by `threeColorabilityC5Free_mem_NP` accepts some bounded certificate on
-- `chordedC5` and rejects every bounded certificate on `pentagon`, `k4`, `rawNonCanonPentagon`,
-- and `[true]`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode chordedC5).length ∧
      R (bitEncode chordedC5, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode pentagon).length →
      R (bitEncode pentagon, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode k4).length →
      R (bitEncode k4, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval rawNonCanonPentagon.length →
      R (rawNonCanonPentagon, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, hiff⟩ := threeColorabilityC5Free_mem_NP
  refine ⟨p, R, hR, (hiff _).mp chordedC5_accepted, ?_, ?_, ?_, ?_⟩
  · intro w hw
    cases hr : R (bitEncode pentagon, w) with
    | false => rfl
    | true =>
      have := (hiff _).mpr ⟨w, hw, hr⟩
      rw [pentagon_rejected] at this
      contradiction
  · intro w hw
    cases hr : R (bitEncode k4, w) with
    | false => rfl
    | true =>
      have := (hiff _).mpr ⟨w, hw, hr⟩
      rw [k4_rejected] at this
      contradiction
  · intro w hw
    cases hr : R (rawNonCanonPentagon, w) with
    | false => rfl
    | true =>
      have := (hiff _).mpr ⟨w, hw, hr⟩
      rw [rawNonCanonPentagon_rejected] at this
      contradiction
  · intro w hw
    cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have := (hiff _).mpr ⟨w, hw, hr⟩
      rw [malformed_rejected] at this
      contradiction

#print axioms threeColorabilityC5Free_mem_NP

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC5FreeMemNP

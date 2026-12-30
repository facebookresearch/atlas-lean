/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumCoverageLocationMemNP
import Mathlib.Tactic.Linarith

/-!
# MAXIMUM COVERAGE LOCATION ON A NETWORK NP membership tests

The tests cover an instance requiring an interior edge point, a zero-length edge instance,
degenerate instances (empty graph, zero facility budget, zero target), malformed instances
(reverse duplicate edges, self-loops, mismatched customer count, zero radius denominator),
an undecodable bit string, and the polynomial-time verifier witnessed by
`maximumCoverageLocation_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumCoverageLocationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation

private theorem accepts_encoding (i : MaximumCoverageLocationInstance) :
    maximumCoverageLocationDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumCoverageLocationFeasible i := by
  simp [maximumCoverageLocationDec, bitDecode_bitEncode]

private theorem univ_fin_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide

/-- One edge `{0, 1}` of length `2`; each vertex has gain `1` and radius `3 / 2`; `1` facility;
target `2`. No vertex covers both customers (`2 ≥ 3 / 2`), whereas the edge midpoint `(0, 1, 1)`
is at distance `1 < 3 / 2` from both. -/
private abbrev interiorInst : MaximumCoverageLocationInstance :=
  (2, [(0, 1, 2)], [(1, 3, 2), (1, 3, 2)], 1, 2)

private theorem interiorInst_accepted :
    maximumCoverageLocationDec (bitEncode interiorInst) = true := by
  apply (accepts_encoding _).2
  have hlen : edgeLength interiorInst s(0, 1) = 2 := by decide
  have hadj : (Graph interiorInst).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hrad : ∀ v, radius interiorInst v = (3 : ℝ) / 2 := by
    intro v
    rcases v with ⟨_ | _ | n, hn⟩
    · simp [radius]
    · simp [radius]
    · exact absurd hn (by simp)
  have hcov : ∀ v, ∃ x ∈ ({(0, 1, (1 : ℝ))} : Finset (Fin interiorInst.1 × Fin interiorInst.1 × ℝ)),
      DistLT interiorInst v x (radius interiorInst v) := by
    intro v
    refine ⟨(0, 1, 1), Finset.mem_singleton_self _, ?_⟩
    rw [hrad]
    rcases v with ⟨_ | _ | n, hn⟩
    · refine Or.inl ⟨SimpleGraph.Walk.nil, ?_⟩
      simp only [walkLength, SimpleGraph.Walk.edges_nil, List.map_nil, List.sum_nil,
        Nat.cast_zero, zero_add]
      linarith
    · refine Or.inr ⟨SimpleGraph.Walk.nil, ?_⟩
      simp only [walkLength, SimpleGraph.Walk.edges_nil, List.map_nil, List.sum_nil,
        Nat.cast_zero, zero_add, hlen, Nat.cast_ofNat]
      linarith
    · exact absurd hn (by simp)
  refine ⟨by unfold WellFormed; decide, {(0, 1, 1)}, by simp, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine Or.inr ⟨hadj, by linarith, ?_⟩
    rw [hlen]
    norm_num
  · rw [Finset.sum_filter, univ_fin_two, Finset.sum_pair (by decide),
      ite_eq_left (hcov 0), ite_eq_left (hcov 1)]
    simp [gain]

/-- A zero-length edge `{0, 1}` allows one facility at vertex `0` to cover both vertices. -/
private abbrev zeroEdgeInst : MaximumCoverageLocationInstance :=
  (2, [(0, 1, 0)], [(1, 1, 1), (1, 1, 1)], 1, 2)

example : maximumCoverageLocationDec (bitEncode zeroEdgeInst) = true := by
  apply (accepts_encoding _).2
  have hadj : (Graph zeroEdgeInst).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hrad : ∀ v, radius zeroEdgeInst v = 1 := by
    intro v
    rcases v with ⟨_ | _ | n, hn⟩
    · simp [radius]
    · simp [radius]
    · exact absurd hn (by simp)
  have hcov : ∀ v, ∃ x ∈ ({(0, 0, (0 : ℝ))} : Finset (Fin zeroEdgeInst.1 × Fin zeroEdgeInst.1 × ℝ)),
      DistLT zeroEdgeInst v x (radius zeroEdgeInst v) := by
    intro v
    refine ⟨(0, 0, 0), Finset.mem_singleton_self _, ?_⟩
    rw [hrad]
    rcases v with ⟨_ | _ | n, hn⟩
    · refine Or.inl ⟨SimpleGraph.Walk.nil, ?_⟩
      simp [walkLength]
    · refine Or.inl ⟨SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil, ?_⟩
      have hlen' : edgeLength zeroEdgeInst s(1, 0) = 0 := by decide
      simp [walkLength, hlen']
    · exact absurd hn (by simp)
  refine ⟨by unfold WellFormed; decide, {(0, 0, 0)}, by simp, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Or.inl ⟨rfl, rfl⟩
  · rw [Finset.sum_filter, univ_fin_two, Finset.sum_pair (by decide),
      ite_eq_left (hcov 0), ite_eq_left (hcov 1)]
    simp [gain]

/-- Empty graph with zero target is accepted. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((0, [], [], 0, 0) : MaximumCoverageLocationInstance)) = true := by
  apply (accepts_encoding _).2
  exact ⟨by unfold WellFormed; decide, ∅, by simp, by simp, by simp⟩

/-- Empty graph with positive target is rejected. -/
private abbrev emptyNoInst : MaximumCoverageLocationInstance :=
  (0, [], [], 0, 1)

private theorem emptyNoInst_rejected :
    maximumCoverageLocationDec (bitEncode emptyNoInst) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_encoding]
  rintro ⟨-, _, -, -, hW⟩
  simp [emptyNoInst] at hW

/-- Zero facility budget with zero target is accepted. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((1, [], [(5, 1, 1)], 0, 0) : MaximumCoverageLocationInstance)) = true := by
  apply (accepts_encoding _).2
  exact ⟨by unfold WellFormed; decide, ∅, by simp, by simp, by simp⟩

/-- Zero facility budget with positive target is rejected. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((1, [], [(5, 1, 1)], 0, 1) : MaximumCoverageLocationInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_encoding]
  rintro ⟨-, P, hcard, -, hW⟩
  have hP : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  subst hP
  simp at hW

/-- Reverse duplicate edges make an instance malformed. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((2, [(0, 1, 1), (1, 0, 1)], [(1, 1, 1), (1, 1, 1)], 1, 0) :
        MaximumCoverageLocationInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_encoding]
  rintro ⟨⟨⟨-, h⟩, -⟩, -⟩
  exact (h (0, 1, 1) (by simp)).2.2.2 (by simp)

/-- A self-loop makes an instance malformed. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((1, [(0, 0, 1)], [(1, 1, 1)], 1, 0) :
        MaximumCoverageLocationInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_encoding]
  rintro ⟨⟨⟨-, h⟩, -⟩, -⟩
  exact (h (0, 0, 1) (by simp)).2.2.1 rfl

/-- A customer with radius denominator `0` makes an instance malformed. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((1, [], [(1, 1, 0)], 1, 0) :
        MaximumCoverageLocationInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_encoding]
  rintro ⟨⟨-, -, h⟩, -⟩
  exact absurd (h (1, 1, 0) (by simp)).2 (by decide)

/-- Mismatched customer list length makes an instance malformed. -/
example :
    maximumCoverageLocationDec
      (bitEncode ((2, [], [(1, 1, 1)], 1, 0) :
        MaximumCoverageLocationInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_encoding]
  rintro ⟨⟨-, hlen, -⟩, -⟩
  exact absurd hlen (by decide)

/-- Undecodable bit string is rejected. -/
example : maximumCoverageLocationDec [true] = false := by
  have hd : bitDecode (α := MaximumCoverageLocationInstance) [true] = none := rfl
  simp [maximumCoverageLocationDec, hd]

/-- Extract the polynomial-time verifier from `maximumCoverageLocation_mem_NP`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode interiorInst).length ∧
      R (bitEncode interiorInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode emptyNoInst).length →
      R (bitEncode emptyNoInst, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumCoverageLocation_mem_NP
  refine ⟨p, R, hR, (h _).mp interiorInst_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode emptyNoInst, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [emptyNoInst_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumCoverageLocationMemNP

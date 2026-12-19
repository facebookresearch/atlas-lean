/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AcyclicPartitionMemNP

/-!
# ACYCLIC PARTITION: NP membership tests

The tests check the exact type of `acyclicPartition_mem_NP` and exercise the verifier on a
nontrivial yes-instance, the empty-graph degenerate case, a well-formed cyclic no-instance,
several malformed instances (zero parameters, wrong weight count, self-loop, duplicate arc, zero
cost), and an undecodable bitstring.
-/

namespace CSLibExtTest.Complexity.NPComplete.AcyclicPartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AcyclicPartition

/-- ACYCLIC PARTITION belongs to NP with its exact stated type. -/
example : acyclicPartitionDec ∈ Cslib.Complexity.NP :=
  acyclicPartition_mem_NP

private theorem accepts_encoding (i : AcyclicPartitionInstance) :
    acyclicPartitionDec (bitEncode i) = true ↔ WellFormed i ∧ AcyclicPartitionFeasible i := by
  simp [acyclicPartitionDec, bitDecode_bitEncode]

/-- Empty graph with positive bounds is a yes-instance. -/
private theorem empty_graph_yes :
    acyclicPartitionDec (bitEncode ((0, [], [], 1, 1) : AcyclicPartitionInstance)) = true := by
  rw [accepts_encoding]
  refine ⟨⟨rfl, by simp, by simp, by simp, by decide, by decide⟩, fun _ => 0, ?_, ?_, ?_⟩
  · intro b h
    cases h with
    | single h => obtain ⟨-, a, ha, -⟩ := h; simp at ha
    | tail _ h => obtain ⟨-, a, ha, -⟩ := h; simp at ha
  · intro b; simp
  · simp

/-- Two vertices of weight `2` joined by a single arc `0 → 1` of cost `1`, with `B = 2` and
`K = 1`: placing vertex `0` in block `0` and vertex `1` in block `1` yields an acyclic quotient,
each block of weight `2 ≤ 2`, and cut cost `1 ≤ 1`. -/
private theorem two_vertex_yes :
    acyclicPartitionDec (bitEncode ((2, [2, 2], [(0, 1, 1)], 2, 1) : AcyclicPartitionInstance)) =
      true := by
  rw [accepts_encoding]
  refine ⟨⟨rfl, by decide, by decide, by decide, by decide, by decide⟩, id, ?_, ?_, ?_⟩
  · have hstep : ∀ b₁ b₂,
        quotientArc (2, [2, 2], [(0, 1, 1)], 2, 1) id b₁ b₂ → b₁ < b₂ := by
      rintro b₁ b₂ ⟨-, a, ha, rfl, rfl⟩
      simp only [List.mem_singleton] at ha
      subst ha
      decide
    have htr : ∀ b₁ b₂,
        Relation.TransGen (quotientArc (2, [2, 2], [(0, 1, 1)], 2, 1) id) b₁ b₂ → b₁ < b₂ := by
      intro b₁ b₂ h
      induction h with
      | single hs => exact hstep _ _ hs
      | tail _ hs ih => exact lt_trans ih (hstep _ _ hs)
    intro b hb
    exact lt_irrefl b (htr b b hb)
  · intro b
    rcases eq_or_ne b 0 with rfl | hb0
    · decide
    · rcases eq_or_ne b 1 with rfl | hb1
      · decide
      · have hempty : (Finset.range 2).filter (fun v => id v = b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv
          simp only [Finset.mem_range] at hv
          change v ≠ b
          omega
        rw [hempty, Finset.sum_empty]
        exact Nat.zero_le _
  · decide

/-- Two vertices of weight `2` in a directed 2-cycle (`0 → 1` and `1 → 0`) with `B = 3` and
`K = 10`: putting both vertices in one block exceeds `B`, while separating them creates a 2-cycle
in the quotient digraph. -/
private theorem two_cycle_no :
    acyclicPartitionDec
      (bitEncode ((2, [2, 2], [(0, 1, 1), (1, 0, 1)], 3, 10) : AcyclicPartitionInstance)) =
      false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, p, hacyc, hwt, -⟩
  by_cases h01 : p 0 = p 1
  · have hsum := hwt (p 0)
    have hfilt : (Finset.range 2).filter (fun v => p v = p 0) = {0, 1} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hv, _⟩; omega
      · rintro (rfl | rfl)
        · exact ⟨by decide, rfl⟩
        · exact ⟨by decide, h01.symm⟩
    rw [hfilt] at hsum
    simp at hsum
  · have h1 : quotientArc (2, [2, 2], [(0, 1, 1), (1, 0, 1)], 3, 10) p (p 0) (p 1) :=
      ⟨h01, (0, 1, 1), by simp, rfl, rfl⟩
    have h2 : quotientArc (2, [2, 2], [(0, 1, 1), (1, 0, 1)], 3, 10) p (p 1) (p 0) :=
      ⟨Ne.symm h01, (1, 0, 1), by simp, rfl, rfl⟩
    exact hacyc (p 0) ((Relation.TransGen.single h1).tail h2)

/-- Malformed instances and undecodable bitstrings are rejected. -/
private theorem malformed_zero_B :
    acyclicPartitionDec (bitEncode ((0, [], [], 0, 1) : AcyclicPartitionInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, -, -, -, hB, -⟩, -⟩
  exact Nat.lt_irrefl 0 hB

private theorem malformed_zero_K :
    acyclicPartitionDec (bitEncode ((0, [], [], 1, 0) : AcyclicPartitionInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, -, -, -, -, hK⟩, -⟩
  exact Nat.lt_irrefl 0 hK

private theorem malformed_zero_weight :
    acyclicPartitionDec (bitEncode ((1, [0], [], 1, 1) : AcyclicPartitionInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, hw, -⟩, -⟩
  exact Nat.lt_irrefl 0 (hw 0 (by simp))

private theorem malformed_weight_length :
    acyclicPartitionDec (bitEncode ((2, [1], [], 2, 1) : AcyclicPartitionInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨hlen, -⟩, -⟩
  exact absurd hlen (by decide)

private theorem malformed_self_loop :
    acyclicPartitionDec
      (bitEncode ((1, [1], [(0, 0, 1)], 1, 1) : AcyclicPartitionInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, -, -, harcs, -⟩, -⟩
  exact (harcs (0, 0, 1) (by simp)).2.2.1 rfl

private theorem malformed_duplicate_arc :
    acyclicPartitionDec
      (bitEncode ((2, [1, 1], [(0, 1, 1), (0, 1, 2)], 2, 5) : AcyclicPartitionInstance)) =
      false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, -, hnodup, -⟩, -⟩
  exact absurd hnodup (by decide)

private theorem malformed_zero_cost :
    acyclicPartitionDec
      (bitEncode ((2, [1, 1], [(0, 1, 0)], 2, 1) : AcyclicPartitionInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, -, -, harcs, -⟩, -⟩
  exact Nat.lt_irrefl 0 (harcs (0, 1, 0) (by simp)).2.2.2

private theorem undecodable_no : acyclicPartitionDec [true] = false := by
  have h : bitDecode (α := AcyclicPartitionInstance) [true] = none := rfl
  simp [acyclicPartitionDec, h]

/-- The NP verifier accepts bounded certificates on yes-instances (including the empty graph) and
rejects every bounded certificate on infeasible, malformed, and undecodable inputs. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((0, [], [], 1, 1) : AcyclicPartitionInstance)).length ∧
        R (bitEncode ((0, [], [], 1, 1) : AcyclicPartitionInstance), w)) ∧
    (∃ w : List Bool,
      w.length ≤
        p.eval (bitEncode ((2, [2, 2], [(0, 1, 1)], 2, 1) : AcyclicPartitionInstance)).length ∧
        R (bitEncode ((2, [2, 2], [(0, 1, 1)], 2, 1) : AcyclicPartitionInstance), w)) ∧
    (∀ w : List Bool,
      w.length ≤
        p.eval
          (bitEncode ((2, [2, 2], [(0, 1, 1), (1, 0, 1)], 3, 10) : AcyclicPartitionInstance)).length →
        R (bitEncode ((2, [2, 2], [(0, 1, 1), (1, 0, 1)], 3, 10) : AcyclicPartitionInstance), w) =
          false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((0, [], [], 0, 1) : AcyclicPartitionInstance)).length →
        R (bitEncode ((0, [], [], 0, 1) : AcyclicPartitionInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((0, [], [], 1, 0) : AcyclicPartitionInstance)).length →
        R (bitEncode ((0, [], [], 1, 0) : AcyclicPartitionInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((1, [0], [], 1, 1) : AcyclicPartitionInstance)).length →
        R (bitEncode ((1, [0], [], 1, 1) : AcyclicPartitionInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((2, [1], [], 2, 1) : AcyclicPartitionInstance)).length →
        R (bitEncode ((2, [1], [], 2, 1) : AcyclicPartitionInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((1, [1], [(0, 0, 1)], 1, 1) : AcyclicPartitionInstance)).length →
        R (bitEncode ((1, [1], [(0, 0, 1)], 1, 1) : AcyclicPartitionInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤
        p.eval (bitEncode ((2, [1, 1], [(0, 1, 1), (0, 1, 2)], 2, 5) : AcyclicPartitionInstance)).length →
        R (bitEncode ((2, [1, 1], [(0, 1, 1), (0, 1, 2)], 2, 5) : AcyclicPartitionInstance), w) =
          false) ∧
    (∀ w : List Bool,
      w.length ≤
        p.eval (bitEncode ((2, [1, 1], [(0, 1, 0)], 2, 1) : AcyclicPartitionInstance)).length →
        R (bitEncode ((2, [1, 1], [(0, 1, 0)], 2, 1) : AcyclicPartitionInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length → R ([true], w) = false) := by
  obtain ⟨p, R, -, hR⟩ := acyclicPartition_mem_NP
  have rej : ∀ x, acyclicPartitionDec x = false →
      ∀ w, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hno w hw
    by_contra h
    have ht := (hR x).mpr ⟨w, hw, by simpa using h⟩
    rw [hno] at ht
    exact Bool.false_ne_true ht
  exact ⟨p, R, (hR _).mp empty_graph_yes, (hR _).mp two_vertex_yes,
    rej _ two_cycle_no, rej _ malformed_zero_B, rej _ malformed_zero_K,
    rej _ malformed_zero_weight, rej _ malformed_weight_length, rej _ malformed_self_loop,
    rej _ malformed_duplicate_arc, rej _ malformed_zero_cost, rej _ undecodable_no⟩

end CSLibExtTest.Complexity.NPComplete.AcyclicPartitionMemNP

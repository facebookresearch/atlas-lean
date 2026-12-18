/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMemNP
meta import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.Complexity
import Mathlib.Tactic.FinCases

/-!
# PARTITION INTO CLIQUES NP membership tests

The tests exercise small positive and negative instances, a sparse positive instance with a large
binary vertex count (`n = 2 ^ 100`), degenerate bounds (`K = 0`, `K > n`), malformed edge lists,
undecodable bit strings, a noncanonical natural-number payload, explicit witnesses on the concrete
verifier `partitionIntoCliquesVerify`, and the bounded-certificate verifier supplied by
`partitionIntoCliques_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques

private abbrev triangle : PartitionIntoCliquesInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 1)

private abbrev pathOne : PartitionIntoCliquesInstance :=
  (3, [(0, 1), (1, 2)], 1)

private abbrev sparseTriangle : PartitionIntoCliquesInstance :=
  (2 ^ 100, [(0, 1), (1, 2), (0, 2)], 2 ^ 100 - 2)

private theorem triangle_accepted : partitionIntoCliquesDec (bitEncode triangle) = true := by
  classical
  simp only [partitionIntoCliquesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, 1, le_rfl, fun _ => 0, fun _ u _ v _ huv => ?_⟩
  refine ⟨huv, ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [triangle]

private theorem pathOne_rejected : partitionIntoCliquesDec (bitEncode pathOne) = false := by
  classical
  simp only [partitionIntoCliquesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, k, hk, c, hc⟩
  change k ≤ 1 at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact (c 0).elim0
  · have hadj := hc 0 (Subsingleton.elim (c 0) 0) (Subsingleton.elim (c 2) 0) (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, pathOne] at hadj

private theorem sparseTriangle_accepted :
    partitionIntoCliquesDec (bitEncode sparseTriangle) = true := by
  classical
  simp only [partitionIntoCliquesDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hwf : WellFormed sparseTriangle := by
    refine ⟨⟨by decide, fun e he => ?_⟩, by decide, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩
  let c : Fin (2 ^ 100) → Fin (2 ^ 100 - 2) := fun v =>
    if h : v.val < 3 then ⟨0, by decide⟩ else ⟨v.val - 2, by omega⟩
  refine ⟨hwf, 2 ^ 100 - 2, le_rfl, c, fun j u hu v hv huv => ?_⟩
  change c u = j at hu
  change c v = j at hv
  have heq : c u = c v := hu.trans hv.symm
  refine ⟨huv, ?_⟩
  by_cases hu3 : u.val < 3 <;> by_cases hv3 : v.val < 3
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp only [sparseTriangle, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  · simp only [c, hu3, hv3, dite_true, dite_false, Fin.mk.injEq] at heq
    omega
  · simp only [c, hu3, hv3, dite_true, dite_false, Fin.mk.injEq] at heq
    omega
  · simp only [c, hu3, hv3, dite_false, Fin.mk.injEq] at heq
    exact absurd (Fin.ext (by omega)) huv

-- Degenerate bounds and malformed edge lists are rejected.
example : partitionIntoCliquesDec
    (bitEncode ((0, [], 0) : PartitionIntoCliquesInstance)) = false := by
  classical
  have h : ¬ WellFormed ((0, [], 0) : PartitionIntoCliquesInstance) := by unfold WellFormed; decide
  simp [partitionIntoCliquesDec, h]

example : partitionIntoCliquesDec (bitEncode ((2, [(0, 1)], 0) : PartitionIntoCliquesInstance)) =
    false := by
  classical
  have h : ¬ WellFormed ((2, [(0, 1)], 0) : PartitionIntoCliquesInstance) := by
    unfold WellFormed; decide
  simp [partitionIntoCliquesDec, h]

example : partitionIntoCliquesDec (bitEncode ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance)) =
    false := by
  classical
  have h : ¬ WellFormed ((2, [(0, 1)], 3) : PartitionIntoCliquesInstance) := by
    unfold WellFormed; decide
  simp [partitionIntoCliquesDec, h]

example : partitionIntoCliquesDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : PartitionIntoCliquesInstance)) = false := by
  classical
  have h : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : PartitionIntoCliquesInstance) := by
    unfold WellFormed; decide
  simp [partitionIntoCliquesDec, h]

example : partitionIntoCliquesDec
    (bitEncode ((2, [(0, 1), (0, 1)], 1) : PartitionIntoCliquesInstance)) = false := by
  classical
  have h : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : PartitionIntoCliquesInstance) := by
    unfold WellFormed; decide
  simp [partitionIntoCliquesDec, h]

-- Undecodable bit strings are rejected.
example : partitionIntoCliquesDec [] = false ∧ partitionIntoCliquesDec [true] = false := by
  have h0 : bitDecode (α := PartitionIntoCliquesInstance) [] = none := rfl
  have h1 : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesDec, h0, h1]

-- A noncanonical natural-number payload (`[false, false]` decodes to `4`) is accepted when
-- feasible.
example : partitionIntoCliquesDec (delimit [false, false] ++
    bitEncode (([(0, 1), (1, 2), (0, 2)], 2) : List (ℕ × ℕ) × ℕ)) = true := by
  classical
  have hd : bitDecode (α := PartitionIntoCliquesInstance) (delimit [false, false] ++
      bitEncode (([(0, 1), (1, 2), (0, 2)], 2) : List (ℕ × ℕ) × ℕ)) =
      some (4, [(0, 1), (1, 2), (0, 2)], 2) := rfl
  simp only [partitionIntoCliquesDec, hd, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, 2, le_rfl,
    fun v => if v.val < 3 then 0 else 1, fun j u hu v hv huv => ?_⟩
  refine ⟨huv, ?_⟩
  fin_cases j <;> fin_cases u <;> fin_cases v <;> simp_all

-- Concrete verifier checks with explicit witnesses.
private abbrev triangleWitness : List (ℕ × ℕ) := [(1, 0), (2, 0)]

-- The two-entry triangle witness passes on both the 3-vertex triangle and the sparse 2^100 input.
#guard partitionIntoCliquesVerify (bitEncode triangle, bitEncode triangleWitness)
#guard partitionIntoCliquesVerify (bitEncode sparseTriangle, bitEncode triangleWitness)

-- Reject a duplicate member (same first coordinate twice).
#guard !partitionIntoCliquesVerify (bitEncode triangle, bitEncode ([(1, 0), (1, 0)] : List (ℕ × ℕ)))
#guard !partitionIntoCliquesVerify (bitEncode triangle, bitEncode ([(1, 0), (1, 2)] : List (ℕ × ℕ)))

-- Reject a vertex appearing both as a member and as a leader (`1` is a member in `(1, 0)` and a
-- leader in `(2, 1)`).
#guard !partitionIntoCliquesVerify (bitEncode triangle, bitEncode ([(1, 0), (2, 1)] : List (ℕ × ℕ)))
#guard !partitionIntoCliquesVerify (bitEncode pathOne, bitEncode ([(1, 0), (2, 1)] : List (ℕ × ℕ)))

-- Reject two nonadjacent members (`0` and `2` in `pathOne`) assigned to the same leader (`1`).
#guard !partitionIntoCliquesVerify (bitEncode pathOne, bitEncode ([(0, 1), (2, 1)] : List (ℕ × ℕ)))

-- Reject malformed framing on the instance and on the certificate.
#guard !partitionIntoCliquesVerify ([true], [])
#guard !partitionIntoCliquesVerify ([true, false], bitEncode triangleWitness)
#guard !partitionIntoCliquesVerify (bitEncode triangle, [true])
#guard !partitionIntoCliquesVerify (bitEncode triangle, [true, false])
#guard !partitionIntoCliquesVerify (bitEncode triangle, delimit [true])

-- The empty witness accepts `(1, [], 1)` and rejects edgeless graphs with `K < n`.
#guard partitionIntoCliquesVerify
  (bitEncode ((1, [], 1) : PartitionIntoCliquesInstance), bitEncode ([] : List (ℕ × ℕ)))
#guard !partitionIntoCliquesVerify
  (bitEncode ((3, [], 2) : PartitionIntoCliquesInstance), bitEncode ([] : List (ℕ × ℕ)))
#guard !partitionIntoCliquesVerify
  (bitEncode ((2, [], 1) : PartitionIntoCliquesInstance), bitEncode ([] : List (ℕ × ℕ)))

-- Noncanonical natural-number payload (`[false, false]` decodes to `4`) passes with the witness.
#guard partitionIntoCliquesVerify
  (delimit [false, false] ++ bitEncode (([(0, 1), (1, 2), (0, 2)], 2) : List (ℕ × ℕ) × ℕ),
    bitEncode triangleWitness)

-- Extract the polynomial-time verifier from `partitionIntoCliques_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      R (bitEncode triangle, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sparseTriangle).length ∧
      R (bitEncode sparseTriangle, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode pathOne).length →
      R (bitEncode pathOne, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length →
      R ([], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := partitionIntoCliques_mem_NP
  have hnil : partitionIntoCliquesDec [] = false := by
    have h0 : bitDecode (α := PartitionIntoCliquesInstance) [] = none := rfl
    simp [partitionIntoCliquesDec, h0]
  refine ⟨p, R, hR, (h _).mp triangle_accepted, (h _).mp sparseTriangle_accepted,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode pathOne, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [pathOne_rejected] at ha
      contradiction
  · cases hr : R ([], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [hnil] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesMemNP

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.VehicleSchedulingOnTree
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import Mathlib.Tactic.FinCases

/-!
# Tests for `VehicleSchedulingOnTree`

Exercises `vehicleSchedulingOnTree_npComplete`: its exact type, its NP verifier on a degenerate
single-vertex yes-instance and on undecodable/malformed no-inputs, and the polynomial-time
many-one reduction it supplies from `PARTITION` on degenerate (`[]`, `[0, 0]`), positive
(`[2, 3, 5]`), negative (`[1, 2]`, `[1, 1, 4]`), and truncated (`[true]`) bitstrings.
-/

namespace CSLibExtTest.Complexity.NPComplete.VehicleSchedulingOnTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionFeasible partitionDec
  partition_npComplete)
open MetaMathlibExt.Complexity.NPComplete.VehicleSchedulingOnTree

-- Exact statement of the NP-completeness theorem.
example :
    vehicleSchedulingOnTreeDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L vehicleSchedulingOnTreeDec :=
  vehicleSchedulingOnTree_npComplete

-- Membership in NP gives a polynomial-time verifier and polynomial bound accepting a degenerate
-- root-only instance (empty edge list) and rejecting every short certificate on the empty
-- bitstring and on a malformed instance with wrong task count.
example : ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (([] : List (ℕ × ℕ × ℕ)), [(0, 1)], 1)).length ∧
      V (bitEncode (([] : List (ℕ × ℕ × ℕ)), [(0, 1)], 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length → V ([], w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ([(0, 0, 0)], [(0, 0)], 1)).length →
      V (bitEncode ([(0, 0, 0)], [(0, 0)], 1), w) = false) := by
  obtain ⟨p, V, hV, hspec⟩ := vehicleSchedulingOnTree_npComplete.1
  refine ⟨V, p, hV, ?_, ?_, ?_⟩
  · have hpos :
        vehicleSchedulingOnTreeDec
          (bitEncode (([] : List (ℕ × ℕ × ℕ)), [(0, 1)], 1)) = true := by
      have hwf : WellFormed (([], [(0, 1)], 1) : VehicleSchedulingOnTreeInstance) := by
        unfold WellFormed; decide
      have hf : VehicleSchedulingOnTreeFeasible
          (([], [(0, 1)], 1) : VehicleSchedulingOnTreeInstance) :=
        ⟨Equiv.refl _, fun _ => 0, fun v => by fin_cases v; decide,
          ⟨.nil, .nil, by simp [pathTime]⟩,
          fun k hk => by fin_cases k; simp at hk,
          ⟨.nil, .nil, by simp [pathTime, handling]⟩⟩
      simp [vehicleSchedulingOnTreeDec, bitDecode_bitEncode, hwf, hf]
    exact (hspec _).mp hpos
  · intro w hlen
    by_contra h
    have ht : V ([], w) = true := Bool.eq_true_of_not_eq_false h
    have hacc : vehicleSchedulingOnTreeDec [] = true := (hspec []).mpr ⟨w, hlen, ht⟩
    have hnil : vehicleSchedulingOnTreeDec [] = false := by
      have hd : bitDecode (α := VehicleSchedulingOnTreeInstance) [] = none := rfl
      simp [vehicleSchedulingOnTreeDec, hd]
    exact Bool.false_ne_true (hnil ▸ hacc)
  · intro w hlen
    by_contra h
    have ht : V (bitEncode ([(0, 0, 0)], [(0, 0)], 1), w) = true :=
      Bool.eq_true_of_not_eq_false h
    have hacc :
        vehicleSchedulingOnTreeDec (bitEncode ([(0, 0, 0)], [(0, 0)], 1)) = true :=
      (hspec _).mpr ⟨w, hlen, ht⟩
    have hbad :
        vehicleSchedulingOnTreeDec (bitEncode ([(0, 0, 0)], [(0, 0)], 1)) = false := by
      have hnw : ¬ WellFormed (([(0, 0, 0)], [(0, 0)], 1) : VehicleSchedulingOnTreeInstance) := by
        unfold WellFormed; decide
      simp [vehicleSchedulingOnTreeDec, bitDecode_bitEncode, hnw]
    exact Bool.false_ne_true (hbad ▸ hacc)

-- Hardness supplies a polynomial-time reduction from `PARTITION` preserving degenerate (`[]`,
-- `[0, 0]`), positive (`[2, 3, 5]`), negative (`[1, 2]`, `[1, 1, 4]`), and truncated (`[true]`)
-- inputs.
example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    vehicleSchedulingOnTreeDec (f (bitEncode ([] : List ℕ))) = true ∧
    vehicleSchedulingOnTreeDec (f (bitEncode ([0, 0] : List ℕ))) = true ∧
    vehicleSchedulingOnTreeDec (f (bitEncode ([2, 3, 5] : List ℕ))) = true ∧
    vehicleSchedulingOnTreeDec (f (bitEncode ([1, 2] : List ℕ))) = false ∧
    vehicleSchedulingOnTreeDec (f (bitEncode ([1, 1, 4] : List ℕ))) = false ∧
    vehicleSchedulingOnTreeDec (f [true]) = false := by
  obtain ⟨f, hf, hred⟩ := vehicleSchedulingOnTree_npComplete.2 partitionDec partition_npComplete.1
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hred]
    simp only [partitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨[], .slnil, rfl⟩
  · rw [← hred]
    simp only [partitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨[], List.nil_sublist _, rfl⟩
  · rw [← hred]
    simp only [partitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨[5], List.Sublist.cons 2 (List.Sublist.cons 3 (List.Sublist.cons_cons 5 .slnil)), rfl⟩
  · rw [← hred]
    simp only [partitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨s, -, hs⟩
    change s.sum * 2 = 3 at hs
    omega
  · rw [← hred]
    simp only [partitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨s, hs, hsum⟩
    change s.sum * 2 = 6 at hsum
    have hcases : s = [] ∨ s = [4] ∨ s = [1] ∨ s = [1, 4] ∨ s = [1, 1] ∨ s = [1, 1, 4] := by
      cases hs with
      | cons _ hs1 =>
        cases hs1 with
        | cons _ hs2 =>
          cases hs2 with
          | cons _ hs3 => cases hs3; exact .inl rfl
          | cons_cons _ hs3 => cases hs3; exact .inr (.inl rfl)
        | cons_cons _ hs2 =>
          cases hs2 with
          | cons _ hs3 => cases hs3; exact .inr (.inr (.inl rfl))
          | cons_cons _ hs3 => cases hs3; exact .inr (.inr (.inr (.inl rfl)))
      | cons_cons _ hs1 =>
        cases hs1 with
        | cons _ hs2 =>
          cases hs2 with
          | cons _ hs3 => cases hs3; exact .inr (.inr (.inl rfl))
          | cons_cons _ hs3 => cases hs3; exact .inr (.inr (.inr (.inl rfl)))
        | cons_cons _ hs2 =>
          cases hs2 with
          | cons _ hs3 => cases hs3; exact .inr (.inr (.inr (.inr (.inl rfl))))
          | cons_cons _ hs3 => cases hs3; exact .inr (.inr (.inr (.inr (.inr rfl))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hsum
  · rw [← hred]
    have hd : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, hd]

end CSLibExtTest.Complexity.NPComplete.VehicleSchedulingOnTree

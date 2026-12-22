/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationNOOSPolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Besides checking `P` membership and malformed inputs, these tests show that the empty instance
accepts at `K = 0` and rejects above it, while opposing parallel constraints of weights `3` and `5`
accept for `K ≤ 5` and reject at `K = 6`. -/

namespace DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientationNOOSPolyTime

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted (noosDec_mem_P)
open MetaMathlibExt.BitstringEncoding (bitEncode)

example : noosDec ∈ Cslib.Complexity.P := noosDec_mem_P

-- An unterminated frame cannot encode an instance.
example : noosDec [true] = false := rfl

-- The tuple is framed correctly, but 3 is not an orientation code.
example : noosDec (bitEncode (([(2, 5, 3, 0)], [], 0) : OOSInstance)) = false := by
  simp [noosDec, oosDecWith, decodeInstance, decodePoint, decodeOrientation]

private theorem empty_instance (k : ℕ) :
    noosDec (bitEncode (([], [], k) : OOSInstance)) = decide (k = 0) := by
  classical
  unfold noosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  change decide (IsNonBranchingCOG [] ∧ OOSAccepts [] [] k) = _
  have hn : IsNonBranchingCOG [] := by
    intro v
    let points := ([] : List (AssemblyPoint ℕ × ℕ))
    have he : (contractedOrderGraph fun i : Fin points.length => (points.get i).1).neighborSet v =
        (∅ : Set ℕ) := by
      ext u
      simp [points, contractedOrderGraph, SimpleGraph.fromRel_adj]
    exact (congrArg Set.ncard he).le.trans (by simp)
  simp [hn, OOSAccepts, oosValue, IsNonConflictingRealization, IsRealization]

example : noosDec (bitEncode (([], [], 0) : OOSInstance)) = true := empty_instance 0
example : noosDec (bitEncode (([], [], 1) : OOSInstance)) = false := empty_instance 1

private def oneEdge := List.ofFn (linearGenome 1)
private def constraints : List (AssemblyPoint ℕ × ℕ) :=
  [(⟨0, 1, some true, some true, by decide⟩, 3),
   (⟨0, 1, some false, some false, by decide⟩, 5)]
private def weighted (k : ℕ) : OOSInstance :=
  ([(0, 1, 0, 0)], [((0, 1, 1, 1), 3), ((0, 1, 2, 2), 5)], k)

private theorem twoScores (k : ℕ) : noosDec (bitEncode (weighted k)) = decide (k ≤ 5) := by
  classical
  unfold noosDec oosDecWith
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  have hd : decodeInstance (weighted k) = some (oneEdge, constraints, k) := rfl
  simp only [hd]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  have hn : IsNonBranchingCOG constraints := by
    intro v
    have hs : (contractedOrderGraph fun i : Fin constraints.length =>
        (constraints.get i).1).neighborSet v ⊆ ({0, 1} : Set ℕ) := by
      intro u hu
      simp only [SimpleGraph.mem_neighborSet, contractedOrderGraph, SimpleGraph.fromRel_adj] at hu
      obtain ⟨_, ⟨i, h⟩ | ⟨i, h⟩⟩ := hu <;> fin_cases i <;> simp_all [constraints]
    exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hA : (oneEdge.get : Fin 1 → _) = linearGenome 1 := by funext i; fin_cases i; rfl
  let O (i : Fin 2) := (constraints.get i).1
  let w (i : Fin 2) : ℝ := (constraints.get i).2
  have hs (s : ℕ → Bool) : oosValue (linearGenome 1) O w (linearRealization 1 s) =
      (if s 0 && s 1 then 3 else if !s 0 && !s 1 then 5 else 0) := by
    rw [oosValue_linear 1 (by intro i; fin_cases i <;> decide), Fin.sum_univ_two]
    have hpos : realizations (O 0) = {(true, true)} := by decide
    have hneg : realizations (O 1) = {(false, false)} := by decide
    change (if (s 0, s 1) ∈ realizations (O 0) then (3 : ℝ) else 0) +
        (if (s 0, s 1) ∈ realizations (O 1) then 5 else 0) = _
    rw [hpos, hneg]
    cases s 0 <;> cases s 1 <;> norm_num
  constructor
  · rintro ⟨_, _, _, q, hq, hk⟩
    change IsNonConflictingRealization oneEdge.get q at hq
    change (k : ℝ) ≤ oosValue oneEdge.get O w q at hk
    rw [hA] at hq hk
    obtain ⟨s, rfl⟩ := (isNonConflictingRealization_linear_iff 1 q).mp hq
    change (k : ℝ) ≤ oosValue (linearGenome 1) O w (linearRealization 1 s) at hk
    have hval := hk.trans_eq (hs s)
    split_ifs at hval <;> norm_cast at hval <;> omega
  · intro hk
    refine ⟨hn, by decide, by decide, linearRealization 1 (fun _ => false), ?_, ?_⟩
    · change IsNonConflictingRealization oneEdge.get _
      rw [hA]
      exact isNonConflictingRealization_linearRealization _ _
    · change (k : ℝ) ≤ oosValue oneEdge.get O w _
      rw [hA]
      exact (show (k : ℝ) ≤ 5 by exact_mod_cast hk).trans_eq (hs (fun _ => false)).symm

-- Parallel constraints count separately, but their opposite orientations cannot both score.
example : noosDec (bitEncode (weighted 5)) = true := twoScores 5
example : noosDec (bitEncode (weighted 6)) = false := twoScores 6

end DomainsTest.Biology.ComputationalBiology.OrderedScaffoldOrientationNOOSPolyTime

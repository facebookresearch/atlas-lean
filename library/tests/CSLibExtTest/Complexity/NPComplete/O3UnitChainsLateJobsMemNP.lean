/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsMemNP
import Mathlib.Data.Fin.VecNotation

/-!
# OPEN SHOP `O3|p_ij=1;chains|ΣU_i` NP membership tests

The tests exercise the verifier provided by `o3UnitChainsLateJobs_mem_NP` across yes-instances
(empty instance, zero due date with budget `1`, single job, two jobs sharing machines in a Latin
square, two chained jobs with budget `1`) and no-instances (zero due date with budget `0`,
infeasible chain, malformed chains with out-of-range job, self-loop, 2-cycle, duplicate arc,
branching out-degree `2`, merging in-degree `2`, non-empty chain on zero jobs, and undecodable
bit strings including the empty string and a lone continuation bit, plus a noncanonical binary
encoding).
-/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
  (F3UnitChainsLateJobsInstance ChainsWellFormed WellFormed)
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness
  (IsUnitOpenShopSchedule)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan (completionTime)

private theorem accepts_encoding (i : F3UnitChainsLateJobsInstance) :
    o3UnitChainsLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ O3UnitChainsLateJobsFeasible i := by
  simp [o3UnitChainsLateJobsDec, bitDecode_bitEncode]

private theorem chains_nil (n : ℕ) : ChainsWellFormed n [] := by
  refine ⟨List.nodup_nil, by simp, by simp, by simp, fun i hc => ?_⟩
  cases hc with
  | single h => simp at h
  | tail _ h => simp at h

private theorem chains_arc_01 (n : ℕ) (hn : 2 ≤ n) : ChainsWellFormed n [(0, 1)] := by
  refine ⟨by decide, by intro a ha; simp at ha; subst ha; omega,
    by decide, by decide, fun i hc => ?_⟩
  have hlt : ∀ a b, Relation.TransGen (fun x y => (x, y) ∈ ([(0, 1)] : List (ℕ × ℕ))) a b →
      a < b := by
    intro a b hab
    induction hab with
    | single h => simp at h; omega
    | tail _ h ih => simp at h; omega
  exact lt_irrefl i (hlt i i hc)

/-- Empty instance (`n = 0`, no chains, `K = 0`): accepted. -/
private theorem empty_yes :
    o3UnitChainsLateJobsDec (bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance)) = true := by
  refine (accepts_encoding _).2 ⟨chains_nil 0, fun _ => Fin.elim0, ?_, by decide⟩
  exact ⟨fun _ a => Fin.elim0 a, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩

/-- Single job with due date `0` and budget `1`: accepted. -/
private theorem zero_due_k1_yes :
    o3UnitChainsLateJobsDec (bitEncode (([0], [], 1) : F3UnitChainsLateJobsInstance)) = true := by
  refine (accepts_encoding _).2 ⟨chains_nil 1, ![![0], ![1], ![2]], ?_, by decide⟩
  unfold IsUnitOpenShopSchedule Prec
  decide

/-- Two independent jobs with due dates `[3, 3]` and `K = 0` via a Latin square: accepted. -/
private theorem latin_yes :
    o3UnitChainsLateJobsDec
      (bitEncode (([3, 3], [], 0) : F3UnitChainsLateJobsInstance)) = true := by
  refine (accepts_encoding _).2 ⟨chains_nil 2, ![![0, 1], ![1, 2], ![2, 0]], ?_, by decide⟩
  unfold IsUnitOpenShopSchedule Prec
  decide

/-- Two chained jobs `0 → 1` with due dates `[3, 3]` and `K = 1`: job `1` is late, accepted. -/
private theorem chain_k1_yes :
    o3UnitChainsLateJobsDec
      (bitEncode (([3, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance)) = true := by
  refine (accepts_encoding _).2 ⟨chains_arc_01 2 le_rfl, ![![0, 3], ![1, 4], ![2, 5]], ?_,
    by decide⟩
  unfold IsUnitOpenShopSchedule Prec
  decide

/-- Noncanonical binary encoding of `([], [], 2)` (`[false]` decodes to `2`): accepted. -/
private def noncanonEmpty : List Bool :=
  delimit [] ++ (delimit [] ++ [false])

private theorem noncanonEmpty_yes : o3UnitChainsLateJobsDec noncanonEmpty = true := by
  have hd : bitDecode (α := F3UnitChainsLateJobsInstance) noncanonEmpty = some ([], [], 2) := rfl
  simp only [o3UnitChainsLateJobsDec, hd, decide_eq_true_eq]
  refine ⟨chains_nil 0, fun _ => Fin.elim0, ?_, by decide⟩
  exact ⟨fun _ a => Fin.elim0 a, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩

/-- Single job with due date `0` and `K = 0`: rejected. -/
private theorem zero_due_k0_no :
    o3UnitChainsLateJobsDec (bitEncode (([0], [], 0) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, σ, -, hcard⟩
  have h0 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
    (Finset.mem_univ (⟨0, by decide⟩ : Fin 1))
  have hle : σ 0 ⟨0, by decide⟩ + 1 ≤
      completionTime (fun _ _ => 1) (fun j k => σ k j) ⟨0, by decide⟩ :=
    Finset.le_sup (f := fun s : Fin 3 => σ s ⟨0, by decide⟩ + 1) (Finset.mem_univ 0)
  simp at h0 hle
  omega

/-- Two chained jobs `0 → 1` with due dates `[3, 3]` and `K = 0`: rejected. -/
private theorem chain_k0_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([3, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, σ, hS, hcard⟩
  have h01 : σ 0 (0 : Fin 2) ≠ σ 1 (0 : Fin 2) := (hS.2.1 0).ne (by decide)
  have h02 : σ 0 (0 : Fin 2) ≠ σ 2 (0 : Fin 2) := (hS.2.1 0).ne (by decide)
  have h12 : σ 1 (0 : Fin 2) ≠ σ 2 (0 : Fin 2) := (hS.2.1 0).ne (by decide)
  have hp : ∀ k : Fin 3, σ k (0 : Fin 2) + 1 ≤ σ 0 (1 : Fin 2) := fun k =>
    hS.2.2 0 1 (by simp [Prec]) k 0
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hc1 : σ 0 (1 : Fin 2) + 1 ≤
      completionTime (fun _ _ => 1) (fun j k => σ k j) (1 : Fin 2) :=
    Finset.le_sup (f := fun s : Fin 3 => σ s (1 : Fin 2) + 1) (Finset.mem_univ 0)
  have hl := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
    (Finset.mem_univ (1 : Fin 2))
  simp only [List.get_eq_getElem, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
    not_lt] at hl
  have hle : σ 0 (1 : Fin 2) + 1 ≤ 3 := hc1.trans hl
  omega

/-- Zero jobs with an arc `(0, 0)`: malformed, rejected. -/
private theorem empty_jobs_arc_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([], [(0, 0)], 0) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, hb, -⟩, -⟩
  exact absurd (hb (0, 0) (by simp)).1 (by decide)

/-- Out-of-range job endpoint in chain: malformed, rejected. -/
private theorem out_of_range_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([3], [(0, 5)], 0) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, hb, -⟩, -⟩
  exact absurd (hb (0, 5) (by simp)).2 (by decide)

/-- Self-loop arc: cycle, malformed, rejected. -/
private theorem self_loop_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([3], [(0, 0)], 1) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact h.2.2.2.2 0 (Relation.TransGen.single (by simp))

/-- Two-cycle `(0, 1), (1, 0)`: malformed, rejected. -/
private theorem two_cycle_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([6, 6], [(0, 1), (1, 0)], 2) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact h.2.2.2.2 0 (Relation.TransGen.tail (b := 1) (Relation.TransGen.single (by simp)) (by simp))

/-- Duplicate arc `(0, 1), (0, 1)`: not `Nodup`, malformed, rejected. -/
private theorem duplicate_arc_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([6, 6], [(0, 1), (0, 1)], 2) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd h.1 (by decide)

/-- Branching out-degree `2`: malformed, rejected. -/
private theorem branch_out_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([9, 9, 9], [(0, 1), (0, 2)], 3) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd (h.2.2.1 (0, 1) (by simp) (0, 2) (by simp) rfl) (by decide)

/-- Merging in-degree `2`: malformed, rejected. -/
private theorem merge_in_no :
    o3UnitChainsLateJobsDec
      (bitEncode (([9, 9, 9], [(0, 2), (1, 2)], 3) : F3UnitChainsLateJobsInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd (h.2.2.2.1 (0, 2) (by simp) (1, 2) (by simp) rfl) (by decide)

/-- Empty bit string is undecodable: rejected. -/
private theorem empty_bits_no : o3UnitChainsLateJobsDec [] = false := by
  have hd : bitDecode (α := F3UnitChainsLateJobsInstance) [] = none := rfl
  simp [o3UnitChainsLateJobsDec, hd]

/-- Lone continuation bit is truncated: rejected. -/
private theorem truncated_no : o3UnitChainsLateJobsDec [true] = false := by
  have hd : bitDecode (α := F3UnitChainsLateJobsInstance) [true] = none := rfl
  simp [o3UnitChainsLateJobsDec, hd]

/-- The verifier given by `o3UnitChainsLateJobs_mem_NP` accepts bounded certificates for all
yes-instances and rejects every bounded certificate for all no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x ∈ [bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance),
        bitEncode (([0], [], 1) : F3UnitChainsLateJobsInstance),
        bitEncode (([3, 3], [], 0) : F3UnitChainsLateJobsInstance),
        bitEncode (([3, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance),
        noncanonEmpty],
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∀ x ∈ [bitEncode (([0], [], 0) : F3UnitChainsLateJobsInstance),
        bitEncode (([3, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance),
        bitEncode (([], [(0, 0)], 0) : F3UnitChainsLateJobsInstance),
        bitEncode (([3], [(0, 5)], 0) : F3UnitChainsLateJobsInstance),
        bitEncode (([3], [(0, 0)], 1) : F3UnitChainsLateJobsInstance),
        bitEncode (([6, 6], [(0, 1), (1, 0)], 2) : F3UnitChainsLateJobsInstance),
        bitEncode (([6, 6], [(0, 1), (0, 1)], 2) : F3UnitChainsLateJobsInstance),
        bitEncode (([9, 9, 9], [(0, 1), (0, 2)], 3) : F3UnitChainsLateJobsInstance),
        bitEncode (([9, 9, 9], [(0, 2), (1, 2)], 3) : F3UnitChainsLateJobsInstance),
        [], [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := o3UnitChainsLateJobs_mem_NP
  refine ⟨p, R, hR, fun x hx => ?_, fun x hx w hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact (h _).mp empty_yes
    · exact (h _).mp zero_due_k1_yes
    · exact (h _).mp latin_yes
    · exact (h _).mp chain_k1_yes
    · exact (h _).mp noncanonEmpty_yes
  · have hno : o3UnitChainsLateJobsDec x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [zero_due_k0_no, chain_k0_no, empty_jobs_arc_no, out_of_range_no, self_loop_no,
        two_cycle_no, duplicate_arc_no, branch_out_no, merge_in_no, empty_bits_no, truncated_no]
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hno] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsLateJobsMemNP

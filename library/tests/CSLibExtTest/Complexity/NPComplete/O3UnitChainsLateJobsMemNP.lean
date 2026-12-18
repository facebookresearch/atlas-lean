/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsMemNP
meta import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Data.Fin.VecNotation

/-!
# OPEN SHOP `O3|p_ij=1;chains|ΣU_i` NP membership tests

The tests cover both the decision problem `o3UnitChainsLateJobsDec` (together with the NP
membership theorem `o3UnitChainsLateJobs_mem_NP`) and direct calls to the certificate verifier
`o3UnitChainsLateJobsVerify`:

* Decision fixtures: yes-instances (empty instance, zero due date with budget `1`, two jobs sharing
  machines in a Latin square, two chained jobs with budget `1`, and a noncanonical binary encoding)
  and no-instances (zero due date with budget `0`, infeasible chain, malformed chains with
  out-of-range job, self-loop, 2-cycle, duplicate arc, branching out-degree `2`, merging in-degree
  `2`, non-empty chain on zero jobs, empty bit string, and truncated bit string).
* Direct verifier fixtures on concrete `(x, w)` bit strings: empty instance and certificate,
  completion exactly at the due date (`C_j = d_j`) and one unit past it, a chain with strictly
  increasing starts on corresponding machines but invalid cross-machine precedence (plus a valid
  control), two late jobs claiming the same late slot (plus a valid two-slot control), malformed
  input and certificate framing, and noncanonical binary numerals in compared and indexed fields
  (due date, chain endpoint, budget, and certificate start time).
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

/-! ### Decision-problem fixtures -/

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

/-! ### Direct tests of `o3UnitChainsLateJobsVerify` -/

private abbrev TestCert :=
  (List ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × ℕ × ℕ)

private def wEmpty : TestCert :=
  (([], [], [], [], []), ([], [], []), ([], 0, 0))

/-- Single job at `(0, 1, 2)`, completing at `3`, with `0` late slots. -/
private def wSingleExact : TestCert :=
  (([((0, 1, 2), (0, 0))], [0], [0, 0, 0], [0, 0, 0], [0, 0, 0]),
    ([], [0], [0]), ([], 0, 1))

/-- Single job at `(0, 1, 2)` marked late in slot `0`. -/
private def wSingleLate : TestCert :=
  (([((0, 1, 2), (0, 0))], [0], [0, 0, 0], [0, 0, 0], [0, 0, 0]),
    ([], [0], [0]), ([0], 1, 1))

/-- Two jobs in a Latin square: job `0` at `(0, 1, 2)` and job `1` at `(1, 2, 0)`, both completing
at `3`, with `0` late slots. -/
private def wLatinExact : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 0), (1, 0))], [0, 1], [0, 1, 0], [0, 0, 1], [1, 0, 0]),
    ([], [0, 0], [0, 0]), ([], 0, 2))

/-- Chain `0 → 1` with increasing starts on each corresponding machine (`0 < 1`, `1 < 2`, `2 < 3`)
and valid machine/job injectivity, but invalid cross-machine precedence (`σ 2 0 = 2 ≮ 1 = σ 0 1`
and `σ 1 0 = 1 ≮ 1 = σ 0 1`). -/
private def wCrossMachineBad : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 3), (1, 0))], [0, 1],
      [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]),
    ([0], [0, 0], [0, 0]), ([], 0, 2))

/-- Valid chain `0 → 1` with job `0` at `(0, 1, 2)` and job `1` at `(3, 4, 5)` (all 9 cross-machine
precedence inequalities hold; both complete by due date `6`). -/
private def wChainValid : TestCert :=
  (([((0, 1, 2), (0, 0)), ((3, 4, 5), (1, 0))], [0, 1],
      [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]),
    ([0], [0, 0], [0, 0]), ([], 0, 2))

/-- Valid chain `0 → 1` on `([3, 3], [(0, 1)], 1)`: job `0` completes at `3 = d₀`, job `1` is late
in slot `0` with `lateInv = [1]`. -/
private def wChainOneLate : TestCert :=
  (([((0, 1, 2), (0, 0)), ((3, 4, 5), (1, 0))], [0, 1],
      [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]),
    ([0], [0, 0], [0, 0]), ([1], 1, 2))

/-- Two late jobs (`d = [2, 2]`, Latin-square schedule) both claiming late slot `0`, with
`lateInv = [0]`. -/
private def wTwoLateOneSlot0 : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 0), (1, 0))], [0, 1], [0, 1, 0], [0, 0, 1], [1, 0, 0]),
    ([], [0, 0], [0, 0]), ([0], 1, 2))

/-- Same two late jobs both claiming late slot `0`, with `lateInv = [1]`. -/
private def wTwoLateOneSlot1 : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 0), (1, 0))], [0, 1], [0, 1, 0], [0, 0, 1], [1, 0, 0]),
    ([], [0, 0], [0, 0]), ([1], 1, 2))

/-- Two late jobs claiming distinct late slots `0` and `1` (`lateInv = [0, 1]`, `L = 2`). -/
private def wTwoLateTwoSlots : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 0), (1, 1))], [0, 1], [0, 1, 0], [0, 0, 1], [1, 0, 0]),
    ([], [0, 0], [0, 0]), ([0, 1], 2, 2))

-- Empty instance and empty certificate.
example : o3UnitChainsLateJobsVerify
    (bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance), bitEncode wEmpty) = true := by
  decide

-- Completion exactly at the due date (`C_j = d_j = 3`) is on time; due date `2` rejects the same
-- schedule with no late slots.
#guard o3UnitChainsLateJobsVerify
  (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance), bitEncode wSingleExact)

#guard !o3UnitChainsLateJobsVerify
  (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance), bitEncode wSingleExact)

#guard o3UnitChainsLateJobsVerify
  (bitEncode (([3, 3], [], 0) : F3UnitChainsLateJobsInstance), bitEncode wLatinExact)

-- Chain with increasing starts on corresponding machines (`0 < 1`, `1 < 2`, `2 < 3`) but invalid
-- cross-machine precedence is rejected; shifting job `1` to `(3, 4, 5)` and changing
-- the due dates to `[6, 6]` passes.
#guard !o3UnitChainsLateJobsVerify
  (bitEncode (([5, 5], [(0, 1)], 0) : F3UnitChainsLateJobsInstance), bitEncode wCrossMachineBad)

#guard o3UnitChainsLateJobsVerify
  (bitEncode (([6, 6], [(0, 1)], 0) : F3UnitChainsLateJobsInstance), bitEncode wChainValid)

#guard o3UnitChainsLateJobsVerify
  (bitEncode (([3, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance), bitEncode wChainOneLate)

-- Two late jobs claiming the same late slot `0` are rejected regardless of which job id `lateInv`
-- stores; distinct slots pass when `K = 2`.
#guard !o3UnitChainsLateJobsVerify
  (bitEncode (([2, 2], [], 1) : F3UnitChainsLateJobsInstance), bitEncode wTwoLateOneSlot0)

#guard !o3UnitChainsLateJobsVerify
  (bitEncode (([2, 2], [], 1) : F3UnitChainsLateJobsInstance), bitEncode wTwoLateOneSlot1)

#guard o3UnitChainsLateJobsVerify
  (bitEncode (([2, 2], [], 2) : F3UnitChainsLateJobsInstance), bitEncode wTwoLateTwoSlots)

-- Malformed input framing and malformed certificate framing are rejected.
example : o3UnitChainsLateJobsVerify ([], bitEncode wEmpty) = false := by decide

example : o3UnitChainsLateJobsVerify ([true], bitEncode wEmpty) = false := by decide

example : o3UnitChainsLateJobsVerify
    (bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance), []) = false := by decide

example : o3UnitChainsLateJobsVerify
    (bitEncode (([], [], 0) : F3UnitChainsLateJobsInstance), [true]) = false := by decide

example : o3UnitChainsLateJobsVerify
    (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance), delimit [] ++ [true]) = false := by
  decide

/-! ### Noncanonical numerals in compared and indexed fields -/

/-- Instance `([4], [], 0)` with due date `4` encoded noncanonically as `[false, false]`. -/
private def xNcDue4 : List Bool :=
  delimit (delimit [false, false]) ++ (delimit [] ++ [])

/-- Instance `([2], [], 0)` with due date `2` encoded noncanonically as `[false]`. -/
private def xNcDue2 : List Bool :=
  delimit (delimit [false]) ++ (delimit [] ++ [])

/-- Instance `([0], [], 2)` with budget `K = 2` encoded noncanonically as `[false]`. -/
private def xNcBudget2 : List Bool :=
  delimit (bitEncode ([0] : List ℕ)) ++ (delimit [] ++ [false])

/-- Instance `([3, 3, 6], [(0, 2)], 0)` with chain endpoint `v = 2` encoded noncanonically as
`[false]` (range-checked against `d.length`, used to index `jobs` and `cInv2`, and compared
in the precedence check). -/
private def xNcChainEndpoint : List Bool :=
  delimit (bitEncode ([3, 3, 6] : List ℕ)) ++
    (delimit (delimit (delimit [] ++ [false])) ++ [])

/-- Valid certificate for `([3, 3, 6], [(0, 2)], 0)`: job `0` at `(0, 1, 2)`, job `1` at
`(1, 2, 0)`, job `2` at `(3, 4, 5)`. -/
private def wNcChainValid : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 0), (1, 0)), ((3, 4, 5), (2, 0))], [0, 1, 2],
      [0, 1, 0, 2, 0, 0], [0, 0, 1, 0, 2, 0], [1, 0, 0, 0, 0, 2]),
    ([0], [0, 0, 0], [0, 0, 0]), ([], 0, 3))

/-- Certificate for `([3, 3, 6], [(0, 2)], 0)` violating cross-machine precedence on arc `(0, 2)`:
job `2` runs at `(2, 3, 4)`, so `σ 2 0 = 2 ≮ 2 = σ 0 2`. -/
private def wNcChainInvalid : TestCert :=
  (([((0, 1, 2), (0, 0)), ((1, 2, 0), (1, 0)), ((2, 3, 4), (2, 0))], [0, 1, 2],
      [0, 1, 2, 0, 0], [0, 0, 1, 2, 0], [1, 0, 0, 0, 2]),
    ([0], [0, 0, 0], [0, 0, 0]), ([], 0, 3))

/-- Certificate decoding to `wSingleExact` with start time `s₂ = 2` encoded noncanonically as
`[false]` (compared against `s₀`, `s₁`, `d₀` and indexed into `mInv2`). -/
private def wNcStart : List Bool :=
  let jobEntry : List Bool :=
    delimit (delimit [] ++ (delimit [true] ++ [false])) ++ (delimit [] ++ [])
  let g1 : List Bool :=
    delimit (delimit jobEntry) ++
      (delimit (bitEncode ([0] : List ℕ)) ++
        (delimit (bitEncode ([0, 0, 0] : List ℕ)) ++
          (delimit (bitEncode ([0, 0, 0] : List ℕ)) ++ bitEncode ([0, 0, 0] : List ℕ))))
  let g2 : List Bool :=
    delimit (bitEncode ([] : List ℕ)) ++
      (delimit (bitEncode ([0] : List ℕ)) ++ bitEncode ([0] : List ℕ))
  let g3 : List Bool :=
    delimit (bitEncode ([] : List ℕ)) ++ (delimit (bitEncode (0 : ℕ)) ++ bitEncode (1 : ℕ))
  delimit g1 ++ (delimit g2 ++ g3)

example : bitDecode (α := F3UnitChainsLateJobsInstance) xNcDue4 = some ([4], [], 0) := rfl

example : bitDecode (α := F3UnitChainsLateJobsInstance) xNcDue2 = some ([2], [], 0) := rfl

example : bitDecode (α := F3UnitChainsLateJobsInstance) xNcBudget2 = some ([0], [], 2) := rfl

example : bitDecode (α := F3UnitChainsLateJobsInstance) xNcChainEndpoint =
    some ([3, 3, 6], [(0, 2)], 0) := rfl

example : bitDecode (α := TestCert) wNcStart = some wSingleExact := rfl

-- Noncanonical due dates compared against operation start times.
#guard o3UnitChainsLateJobsVerify (xNcDue4, bitEncode wSingleExact)

#guard !o3UnitChainsLateJobsVerify (xNcDue2, bitEncode wSingleExact)

-- Noncanonical budget `K = 2` compared against `L = 1`.
#guard o3UnitChainsLateJobsVerify (xNcBudget2, bitEncode wSingleLate)

-- The noncanonical chain endpoint `v = 2` is range-checked against `d.length`, used to index
-- `jobs` and `cInv2`, and checked for cross-machine precedence.
#guard o3UnitChainsLateJobsVerify (xNcChainEndpoint, bitEncode wNcChainValid)

#guard !o3UnitChainsLateJobsVerify (xNcChainEndpoint, bitEncode wNcChainInvalid)

-- Noncanonical start time `s₂ = 2` in the certificate, indexed into `mInv2` and compared against
-- the due date `3` (accepted) and `2` (rejected).
#guard o3UnitChainsLateJobsVerify
  (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance), wNcStart)

#guard !o3UnitChainsLateJobsVerify
  (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance), wNcStart)

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsLateJobsMemNP

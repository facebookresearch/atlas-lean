/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to two-processor open shop with chains

We derive a reduction from PARTITION. For a list of positive weights of total `2 * b`,
a chain of three jobs forces a long operation on the first machine between two windows
of length at most `2 * b + 1` each. Doubling the weights makes the extra unit harmless
and leaves room for distinct start times even for the zero-duration operations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

open BitstringEncoding ComplexityTheory Partition
open NoWaitFlowShopScheduling (taskLength)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def jobs (b : ℕ) (xs : List ℕ) : List (List ℕ) :=
  [0, 2 * b] :: [4 * b + 2, 0] :: [0, 2 * b] :: xs.map (fun x => [2 * x, 0])

private abbrev shop (b : ℕ) (xs : List ℕ) : TwoProcessorOpenShopChainsInstance :=
  ((2, jobs b xs, 8 * b + 3), [(0, 1), (1, 2)])

private theorem shop_wellFormed (b : ℕ) (xs : List ℕ) : WellFormed (shop b xs) := by
  refine ⟨by simp [NoWaitFlowShopScheduling.WellFormed, jobs], rfl, by simp,
    by simp [jobs], by simp, by simp, ?_⟩
  intro i hi
  have inc : ∀ a b : ℕ, (a, b) ∈ [(0, 1), (1, 2)] → a < b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  have loop := Relation.TransGen.lift (p := (· < ·)) id inc i i hi
  rw [Relation.transGen_eq_self] at loop
  exact (lt_irrefl i) loop

-- Put the items at odd times on machine 0, leaving time 0 for the first chain job.
-- Their empty operations on machine 1 have distinct starts during the separator.
private def start (b : ℕ) (t : List ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 * b + 1
  | 2 => if p = 0 then 8 * b + 3 else 6 * b + 3
  | j + 3 => if p = 0 then 2 * t.getD j 0 + 1 else 2 * b + 2 + j

private def duration (b : ℕ) (xs : List ℕ) (p j : ℕ) : ℕ :=
  ((jobs b xs).getD j []).getD p 0

private theorem item_duration (b : ℕ) {xs : List ℕ} (p j : ℕ) (hj : j < xs.length) :
    duration b xs p (j + 3) = [2 * xs.getD j 0, 0].getD p 0 := by
  simp [duration, jobs, hj]

private theorem duration_eq (b : ℕ) (xs : List ℕ) (p : Fin 2) (j : Fin (jobs b xs).length) :
    taskLength (shop b xs).1 p j = duration b xs p j := by
  simp [taskLength, shop, duration, j.isLt]

private theorem schedule_of_sublist {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b)
    (pos : ∀ x ∈ xs, 0 < x) {s : List ℕ} (hs : s.Sublist xs) (hb : s.sum = b) :
    TwoProcessorOpenShopChainsFeasible (shop b xs) := by
  obtain ⟨t, _, win, sep⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := 3 * b + 1)
    (d := 4 * b + 1) (by omega) (by omega) (by omega)
  have count : xs.length ≤ 2 * b := (List.length_le_sum_of_one_le xs pos).trans_eq total
  have positive (j : ℕ) (hj : j < xs.length) : 0 < xs.getD j 0 := by
    simpa [hj] using pos xs[j] (List.getElem_mem hj)
  have pair (p : Fin 2) (i j : ℕ) (hj : j < xs.length + 3) (hij : i < j) :
      (start b t p i < start b t p j ∧ start b t p i + duration b xs p i ≤ start b t p j) ∨
      (start b t p j < start b t p i ∧ start b t p j + duration b xs p j ≤ start b t p i) := by
    by_cases hj' : j < 3
    · have hi : i < 3 := hij.trans hj'
      interval_cases j <;> interval_cases i <;> fin_cases p <;>
        simp [start, duration, jobs] <;> omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hj')
    have h : j < xs.length := by omega
    rw [item_duration b _ j h]
    by_cases hi : i < 3
    · have hw := win j h
      have hp := positive j h
      interval_cases i <;> fin_cases p <;> simp [start, duration, jobs] at hp hw ⊢ <;> omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    have hi' : i < xs.length := by omega
    have hp := positive i hi'
    have hq := positive j h
    have hsep := sep i hi' j h (by omega)
    rw [item_duration b _ i hi']
    fin_cases p <;> simp [start] at hp hq hsep ⊢ <;> omega
  have different (p : Fin 2) (i j : Fin (jobs b xs).length) (hne : i ≠ j) :
      (start b t p i < start b t p j ∧ start b t p i + duration b xs p i ≤ start b t p j) ∨
      (start b t p j < start b t p i ∧ start b t p j + duration b xs p j ≤ start b t p i) := by
    have len : (jobs b xs).length = xs.length + 3 := by simp [jobs]
    rcases lt_or_gt_of_ne hne with h | h
    · exact pair p i j (len ▸ j.isLt) h
    · exact (pair p j i (len ▸ i.isLt) h).symm
  refine ⟨fun p j => start b t p j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p i j he
    by_contra hne
    exact (different p i j hne).elim (fun h => h.1.ne he) (fun h => h.1.ne' he)
  · intro p j i hlt
    have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _ hlt)
    rw [duration_eq]
    exact ((different p i j hne).resolve_right (fun h => h.1.not_ge hlt.le)).2
  · intro j p q hpq
    rw [duration_eq, duration_eq]
    have zero : duration b xs 0 j = 0 ∨ duration b xs 1 j = 0 := by
      obtain ⟨_ | _ | _ | j, hj⟩ := j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · right
        rw [item_duration b 1 j (by simpa [jobs] using hj)]
        rfl
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp at hpq
    all_goals rcases zero with h | h <;> simp [h]
  · rintro p ⟨j, hj⟩
    rw [duration_eq]
    change start b t p j + duration b xs p j ≤ 8 * b + 3
    change Fin 2 at p
    by_cases small : j < 3
    · interval_cases j <;> fin_cases p <;> simp [start, duration, jobs] <;> omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt small)
    have h : j < xs.length := by simpa [jobs] using hj
    have hw := win j h
    rw [item_duration b _ j h]
    fin_cases p <;> simp [start] at hw ⊢ <;> omega
  · intro i j he p q
    rw [duration_eq]
    change start b t p i + duration b xs p i ≤ start b t q j
    change Fin 2 at p q
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj] <;>
      fin_cases p <;> fin_cases q <;> simp [start, duration, jobs] <;> omega

-- The first and last jobs each need `2 * b` time on the second machine. Hence the
-- separator starts between `2 * b` and `2 * b + 1`. Halving all start times, rounding
-- down, puts the weights into two windows of length exactly `b`.
private theorem sublist_of_schedule {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b)
    (h : TwoProcessorOpenShopChainsFeasible (shop b xs)) :
    ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  obtain ⟨σ, ⟨inj, sep, _, fin⟩, chain⟩ := h
  let first : Fin (jobs b xs).length := ⟨0, by simp [jobs]⟩
  let mid : Fin (jobs b xs).length := ⟨1, by simp [jobs]⟩
  let last : Fin (jobs b xs).length := ⟨2, by simp [jobs]⟩
  have left : σ 1 first + 2 * b ≤ σ 0 mid := chain first mid (by simp [first, mid]) 1 0
  have right : σ 0 mid + (4 * b + 2) ≤ σ 1 last := chain mid last (by simp [mid, last]) 0 1
  have stop : σ 1 last + 2 * b ≤ 8 * b + 3 := fin 1 last
  let item (j : ℕ) (hj : j < xs.length) : Fin (jobs b xs).length := ⟨j + 3, by simpa [jobs]⟩
  let t (j : ℕ) := if hj : j < xs.length then σ 0 (item j hj) else 0
  have size (j : ℕ) (hj : j < xs.length) :
      taskLength (shop b xs).1 0 (item j hj) = 2 * xs.getD j 0 := by
    simp [taskLength, item, shop, jobs, hj]
  have separate (j k : Fin (jobs b xs).length) (hne : j ≠ k) :
      σ 0 j + taskLength (shop b xs).1 0 j ≤ σ 0 k ∨
      σ 0 k + taskLength (shop b xs).1 0 k ≤ σ 0 j :=
    (lt_or_gt_of_ne ((inj 0).ne hne)).imp (sep 0 k j) (sep 0 j k)
  apply FlowShop.sublist_of_two_windows (r := 3 * b + 1) total (fun j => t j / 2)
  · intro j hj
    have h := separate (item j hj) mid (by simp [item, mid, Fin.ext_iff])
    rw [size j hj, show taskLength (shop b xs).1 0 mid = 4 * b + 2 from rfl] at h
    simp only [t, dite_eq_left hj]
    omega
  · intro j hj
    have h := fin 0 (item j hj)
    rw [size j hj] at h
    change σ 0 (item j hj) + 2 * xs.getD j 0 ≤ 8 * b + 3 at h
    simp only [t, dite_eq_left hj]
    omega
  · intro j hj k hk hjk
    have h := separate (item j hj) (item k hk) (by simp [item, Fin.ext_iff, hjk.ne])
    rw [size j hj, size k hk] at h
    simp only [t, dite_eq_left hj, dite_eq_left hk]
    omega

private theorem shop_correct (xs : List ℕ) :
    PartitionFeasible xs ↔
      TwoProcessorOpenShopChainsFeasible (shop xs.sum ((xs.map (· * 2)).filter (· != 0))) := by
  rw [feasible_iff_doubled_sublist]
  have total : ((xs.map (· * 2)).filter (· != 0)).sum = 2 * xs.sum := by
    rw [List.sum_filter_bne_zero]
    simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
  constructor
  · rintro ⟨s, hs, hb⟩
    refine schedule_of_sublist total ?_ (hs.filter (· != 0)) ((List.sum_filter_bne_zero s).trans hb)
    intro x hx
    exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hx).2)
  · intro h
    obtain ⟨s, hs, hb⟩ := sublist_of_schedule total h
    exact ⟨s, hs.trans List.filter_sublist, hb⟩

-- On the canonical output of the PARTITION-to-SUBSET-SUM machine, the first field is
-- the original sum and the second is the list of doubled weights. Discard zeros, since
-- the schedule requires distinct starts even for operations of length zero.
private theorem polyShop : PolyRaw (fun p : ℕ × List ℕ => shop p.1 (p.2.filter (· != 0))) := by
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := BinaryNatArith.natMul_raw
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have keep : PolyRaw (fun l : List ℕ => l.filter (· != 0)) := by
    have one : PolyRaw (fun p : List ℕ × ℕ => if decide (p.2 = 0) then [] else [p.2]) :=
      PolyRaw.ite ((PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
        PolyRaw.nil PolyRaw.snd.singleton
    apply (PolyRaw.listFlatMap (f := fun _ a => if decide (a = 0) then [] else [a])
      PolyRaw.id one).congr
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons, ih]
      by_cases ha : a = 0 <;> simp [ha]
  have items : PolyRaw (fun l : List ℕ => l.map (fun x => [2 * x, 0])) :=
    PolyRaw.listMap (f := fun _ x => [2 * x, 0]) PolyRaw.id
      ((((PolyRaw.const 2).pair PolyRaw.snd).comp mul).cons (PolyRaw.const [0]))
  have edge : PolyRaw (fun b : ℕ => [0, 2 * b]) :=
    (PolyRaw.const 0).cons (((PolyRaw.const 2).pair PolyRaw.id).comp mul).singleton
  have affine (m c : ℕ) : PolyRaw (fun b : ℕ => m * b + c) :=
    ((((PolyRaw.const m).pair PolyRaw.id).comp mul).pair (PolyRaw.const c)).comp add
  have mid : PolyRaw (fun b : ℕ => [4 * b + 2, 0]) := (affine 4 2).cons (PolyRaw.const [0])
  have rows : PolyRaw (fun p : ℕ × List ℕ => jobs p.1 (p.2.filter (· != 0))) :=
    (PolyRaw.fst.comp edge).cons ((PolyRaw.fst.comp mid).cons
      ((PolyRaw.fst.comp edge).cons (PolyRaw.snd.comp (keep.comp items))))
  exact ((PolyRaw.const 2).pair (rows.pair (PolyRaw.fst.comp (affine 8 3)))).pair
    (PolyRaw.const [(0, 1), (1, 2)])

private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed partitionDec twoProcessorOpenShopChainsDec := by
  classical
  obtain ⟨f, hf, hspec⟩ := polyShop
  have valid := polyDecodable_list polyDecodable_nat (fun x => x) polyId
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf)
    (polyConst []), fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some xs =>
    have enc : reduceToSubsetSum x = bitEncode (xs.sum, xs.map (· * 2)) := by
      simp only [reduceToSubsetSum, h, ← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS]
      rfl
    simp only [partitionDec, h, Option.isSome_some, ite_true, Function.comp_apply, enc, hspec,
      twoProcessorOpenShopChainsDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right (shop_wellFormed ..),
      shop_correct]

/-- **SAT reduces to OPEN SHOP `O2|chains|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Tanaev, Sotskov and Strusevich (1994), as recorded in the
Brucker-Knust classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_twoProcessorOpenShopChains :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorOpenShopChainsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partition_reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

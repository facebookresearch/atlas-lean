/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to serial batching with total tardiness

Double the entries of a PARTITION instance of sum `B`. A large setup time rules out a third
batch. Two zero-time jobs due at `setup B + B` must be in the first batch. Each other job is
due one processing time before the earliest possible finish of two batches. Thus if the first
batch has load `A`, the tardiness is at least `2 * (A - B) + (2 * B - A)` with truncated
subtraction. A budget of `B` forces, and is attained by, an equal split.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

open BitstringEncoding ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def setup (B : ℕ) := 4 * B + 1

private def finish (B : ℕ) := 2 * (setup B + B)

private abbrev withAnchors (B : ℕ) (jobs : List (ℕ × ℕ)) : SerialBatchingTotalTardinessInstance :=
  (setup B, (0, setup B + B) :: (0, setup B + B) :: jobs, B)

private abbrev Job (jobs : List (ℕ × ℕ)) := Fin (jobs.length + 2)

private def duration (jobs : List (ℕ × ℕ)) (i : Fin jobs.length) := (jobs.get i).1

section Schedule

variable {B : ℕ} {jobs : List (ℕ × ℕ)}

-- The two additional jobs affect the cost, but not the load of any batch.
private theorem batch_eq (b : Job jobs → ℕ) (S : ℕ → ℕ) (k : ℕ) :
    batchCompletion (withAnchors B jobs) b S k = S k + setup B +
      ∑ i ∈ univ.filter (fun i : Fin jobs.length => b i.succ.succ = k), duration jobs i := by
  unfold batchCompletion
  rw [sum_filter]
  change S k + setup B + (∑ j : Job jobs, if b j = k then proc (withAnchors B jobs) j else 0) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_filter]
  simp [proc, withAnchors, duration]

private theorem cost_eq (b : Job jobs → ℕ) (S : ℕ → ℕ) :
    (∑ j, (completion (withAnchors B jobs) b S j - due (withAnchors B jobs) j)) =
      (batchCompletion (withAnchors B jobs) b S (b 0) - (setup B + B)) +
      ((batchCompletion (withAnchors B jobs) b S (b (Fin.succ 0)) - (setup B + B)) +
      ∑ i : Fin jobs.length,
        (batchCompletion (withAnchors B jobs) b S (b i.succ.succ) - (jobs.get i).2)) := by
  change (∑ j : Job jobs, (completion (withAnchors B jobs) b S j - due (withAnchors B jobs) j)) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

-- Schedule the chosen positions with the anchors, then the complement without idle time.
private theorem schedule_of_split (ht : ∑ i, duration jobs i = 2 * B)
    (hd : ∀ i, (jobs.get i).2 = finish B - duration jobs i)
    (I : Finset (Fin jobs.length)) (hI : ∑ i ∈ I, duration jobs i = B) :
    SerialBatchingTotalTardinessFeasible (withAnchors B jobs) := by
  have hrest : ∑ i ∈ Iᶜ, duration jobs i = B := by
    have h := I.sum_add_sum_compl (duration jobs)
    omega
  let b : Job jobs → ℕ := Fin.cons 0 (Fin.cons 0 (fun i => if i ∈ I then 0 else 1))
  let S := fun k : ℕ => if k = 0 then 0 else setup B + B
  have hb (j : Job jobs) : b j = 0 ∨ b j = 1 := by
    refine Fin.cases (Or.inl rfl) (fun i => Fin.cases (Or.inl rfl) (fun k => ?_) i) j
    by_cases hk : k ∈ I <;> simp [b, hk]
  have h₀ : batchCompletion (withAnchors B jobs) b S 0 = setup B + B := by
    have h : univ.filter (fun i : Fin jobs.length => b i.succ.succ = 0) = I := by
      ext i
      simp [b]
    rw [batch_eq, h, hI, show S 0 = 0 from rfl, zero_add]
  have h₁ : batchCompletion (withAnchors B jobs) b S 1 = finish B := by
    have h : univ.filter (fun i : Fin jobs.length => b i.succ.succ = 1) = Iᶜ := by
      ext i
      simp [b]
    rw [batch_eq, h, hrest, show S 1 = setup B + B from rfl, finish]
    omega
  refine ⟨b, S, ?_, ?_⟩
  · intro j k hjk
    have := hb j
    have := hb k
    rw [show b j = 0 by omega, h₀, show b k = 1 by omega]
    exact le_rfl
  · rw [cost_eq, show b 0 = 0 from rfl, show b (Fin.succ 0) = 0 from rfl, h₀,
      Nat.sub_self, zero_add, zero_add, ← sum_add_sum_compl I]
    have hsmall (i) : duration jobs i ≤ 2 * B :=
      (single_le_sum (f := duration jobs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ht
    have hon : ∑ i ∈ I,
        (batchCompletion (withAnchors B jobs) b S (b i.succ.succ) - (jobs.get i).2) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [show b i.succ.succ = 0 by simp [b, hi], h₀, hd, finish, setup]
      have := hsmall i
      omega
    rw [hon, zero_add]
    refine le_trans (sum_le_sum ?_) hrest.le
    intro i hi
    rw [show b i.succ.succ = 1 by simp [b, mem_compl.mp hi], h₁, hd]
    omega

-- The first anchor identifies the first occupied batch, whatever its index.
private theorem split_of_schedule (ht : ∑ i, duration jobs i = 2 * B)
    (hd : ∀ i, (jobs.get i).2 = finish B - duration jobs i)
    (hf : SerialBatchingTotalTardinessFeasible (withAnchors B jobs)) :
    ∃ I : Finset (Fin jobs.length), ∑ i ∈ I, duration jobs i = B := by
  obtain ⟨b, S, hs, hcost⟩ := hf
  rw [cost_eq] at hcost
  let C := batchCompletion (withAnchors B jobs) b S
  let t := fun i : Fin jobs.length => C (b i.succ.succ) - (jobs.get i).2
  change C (b 0) - (setup B + B) + (C (b (Fin.succ 0)) - (setup B + B) + ∑ i, t i) ≤ B
    at hcost
  have hsetup : setup B = 4 * B + 1 := rfl
  have hbase (k) : setup B ≤ C k := by
    unfold C batchCompletion
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have step (j k : Job jobs) (h : b j < b k) : C (b j) + setup B ≤ C (b k) := by
    have hstart : C (b j) ≤ S (b k) := hs j k h
    exact (Nat.add_le_add_right hstart _).trans (Nat.le_add_right _ _)
  -- Either anchor in a later batch would alone exceed the budget.
  have first (j : Job jobs) : b 0 ≤ b j ∧ b (Fin.succ 0) ≤ b j := by
    have := hbase (b j)
    constructor <;> by_contra! h <;> have := step _ _ h <;> omega
  have heq := le_antisymm (first 0).2 (first (Fin.succ 0)).1
  rw [heq] at hcost
  let I := univ.filter fun i : Fin jobs.length => b i.succ.succ = b 0
  have hload : C (b 0) = S (b 0) + setup B + ∑ i ∈ I, duration jobs i := batch_eq b S _
  have later (i) (hi : i ∈ Iᶜ) : b 0 < b i.succ.succ := by
    exact lt_of_le_of_ne (first _).1 fun h =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
  -- Three occupied batches cost three setups, even with gaps and idle time.
  have last (i j : Fin jobs.length) (hi : i ∈ Iᶜ) : b j.succ.succ ≤ b i.succ.succ := by
    by_contra! h
    have h₁ := step _ _ (later i hi)
    have h₂ := step _ _ h
    have hj : t j ≤ ∑ k, t k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    change C (b j.succ.succ) - (jobs.get j).2 ≤ ∑ k, t k at hj
    rw [hd, finish] at hj
    omega
  -- All remaining jobs therefore finish together, no earlier than `finish B`.
  -- Their tardiness covers their entire load.
  have htotal := I.sum_add_sum_compl (duration jobs)
  have hlower : ∑ i ∈ Iᶜ, duration jobs i ≤ ∑ i, t i := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (subset_univ Iᶜ))
    intro i hi
    have hsub : Iᶜ ⊆ univ.filter (fun j : Fin jobs.length => b j.succ.succ = b i.succ.succ) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, le_antisymm (last i j hi) (last j i hj)⟩
    have htail := sum_le_sum_of_subset (f := duration jobs) hsub
    have hstart : C (b 0) ≤ S (b i.succ.succ) := hs _ _ (later i hi)
    have hsmall : duration jobs i ≤ ∑ j ∈ Iᶜ, duration jobs j :=
      single_le_sum (fun _ _ => Nat.zero_le _) hi
    unfold t C
    rw [batch_eq, hd, finish]
    omega
  exact ⟨I, by omega⟩

end Schedule

private def ofPartition (xs : List ℕ) : SerialBatchingTotalTardinessInstance :=
  withAnchors xs.sum ((xs.map (· * 2)).map fun p => (p, finish xs.sum - p))

private theorem ofPartition_correct (xs : List ℕ) :
    (WellFormed (ofPartition xs) ∧ SerialBatchingTotalTardinessFeasible (ofPartition xs)) ↔
      Partition.PartitionFeasible xs := by
  let jobs := (xs.map (· * 2)).map fun p => (p, finish xs.sum - p)
  have hw : WellFormed (ofPartition xs) := Nat.succ_pos _
  have hd (i : Fin jobs.length) : (jobs.get i).2 = finish xs.sum - duration jobs i := by
    simp [duration, jobs]
  -- Work with positions: two equal weights can go in different batches.
  have hm : (List.finRange jobs.length).map (duration jobs) = xs.map (· * 2) := by
    change (List.finRange jobs.length).map (Prod.fst ∘ jobs.get) = _
    rw [← List.map_map, List.map_get_finRange]
    simp [jobs, Function.comp_def]
  have ht : ∑ i, duration jobs i = 2 * xs.sum := by
    rw [Fin.sum_univ_def, hm]
    simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) (duration jobs) xs.sum
  rw [hm] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  rw [and_iff_right hw, Partition.feasible_iff_doubled_sublist, hsub]
  exact ⟨split_of_schedule ht hd, fun ⟨I, hI⟩ => schedule_of_split ht hd I hI⟩

-- As in MultiprocessorSchedulingSpeedFactorsHardness, the PARTITION membership map
-- already writes the total and doubled list in the encoding of a pair.
private theorem poly_ofPartition : PolyRaw ofPartition := by
  have both : PolyRaw (fun xs : List ℕ => (xs.sum, xs.map (· * 2))) := by
    refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum, fun xs => ?_⟩
    rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
    exact (Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS _ _).symm
  have total : PolyRaw (fun xs : List ℕ => xs.sum) := both.comp PolyRaw.fst
  have hs : PolyRaw (fun xs : List ℕ => setup xs.sum) :=
    ((PolyRaw.const 4).natMul total).natAdd (PolyRaw.const 1)
  have ha := (PolyRaw.const 0).pair (hs.natAdd total)
  have hf : PolyRaw (fun xs : List ℕ => finish xs.sum) :=
    (PolyRaw.const 2).natMul (hs.natAdd total)
  have hj := PolyRaw.listMap (f := fun xs p => (p, finish xs.sum - p)) (both.comp PolyRaw.snd)
    (PolyRaw.snd.pair ((PolyRaw.fst.comp hf).natSub PolyRaw.snd))
  exact hs.pair ((ha.cons (ha.cons hj)).pair total)

-- A decoding failure gives a malformed instance with setup time zero.
private def reduce (x : List Bool) := bitEncode ((bitDecode x).elim (0, [], 0) ofPartition)

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = serialBatchingTotalTardinessDec (reduce x) := by
  classical
  unfold Partition.partitionDec serialBatchingTotalTardinessDec reduce
  rw [bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed]
  | some xs =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (ofPartition_correct xs).symm

/-- **SAT reduces to SERIAL-BATCHING TOTAL TARDINESS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Baptiste and Jouglet (2001); Du and Leung (1990). -/
public theorem satDec_polyManyOneRed_serialBatchingTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec serialBatchingTotalTardinessDec := by
  have hp : IsPolyTime reduce :=
    (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (polyDecodable_list polyDecodable_nat) poly_ofPartition (0, [], 0)).comp
      KeyTheorems.PHCollapse.polyEncode
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduce, hp, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

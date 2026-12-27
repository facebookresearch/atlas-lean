/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to serial batching with weighted late jobs

`satDec_polyManyOneRed_serialBatchingWeightedLateJobs`: a polynomial-time many-one reduction from
SAT to `1|s-batch|Σw_jU_j`.

This reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

open BitstringEncoding ComplexityTheory Partition
open Computability (encodeNat)
open SerialBatchingWeightedCompletion
  (numJobs proc weight batchCompletion IsBatchSchedule completion)

/-! ### The scheduling instance -/

-- From a SUBSET SUM instance `xs` with target `b` and `xs.sum = 2 * b`: setup time `1`, one job
-- with processing time and weight `2 * x` per item `x`, every due date `2 * b + 1`, and bound
-- `2 * b`.
private def inst (b : ℕ) (xs : List ℕ) : SerialBatchingWeightedLateJobsInstance :=
  ((1, xs.map (fun x => (2 * x, 2 * x)), 2 * b), xs.map fun _ => 2 * b + 1)

-- The jobs of the instance.
private abbrev Job (b : ℕ) (xs : List ℕ) : Type := Fin (numJobs (inst b xs).1)

section Facts

variable {b : ℕ} {xs : List ℕ}

private theorem numJobs_inst : numJobs (inst b xs).1 = xs.length := by
  simp [inst, numJobs]

private theorem proc_eq (j : Job b xs) : proc (inst b xs).1 j = 2 * xs.getD j 0 := by
  have hj : (j : ℕ) < xs.length := lt_of_lt_of_eq j.2 numJobs_inst
  change ((List.map (fun x => (2 * x, 2 * x)) xs).get ⟨j, by simpa using hj⟩).1 = _
  rw [List.getD_eq_getElem _ _ hj]
  simp

private theorem weight_eq (j : Job b xs) : weight (inst b xs).1 j = 2 * xs.getD j 0 := by
  have hj : (j : ℕ) < xs.length := lt_of_lt_of_eq j.2 numJobs_inst
  change ((List.map (fun x => (2 * x, 2 * x)) xs).get ⟨j, by simpa using hj⟩).2 = _
  rw [List.getD_eq_getElem _ _ hj]
  simp

private theorem dueDate_eq (j : Job b xs) : dueDate (inst b xs) j = 2 * b + 1 := by
  have hj : (j : ℕ) < xs.length := lt_of_lt_of_eq j.2 numJobs_inst
  simp only [dueDate, inst]
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

private theorem batchCompletion_eq (bt : Job b xs → ℕ) (S : ℕ → ℕ) (k : ℕ) :
    batchCompletion (inst b xs).1 bt S k =
      S k + 1 + ∑ j ∈ Finset.univ.filter (fun j => bt j = k), 2 * xs.getD j 0 := by
  unfold batchCompletion
  rw [Finset.sum_congr rfl fun j _ => proc_eq j]
  rfl

private theorem wellFormed_inst : WellFormed (inst b xs) :=
  ⟨by simp [SerialBatchingWeightedCompletion.WellFormed, inst], by simp [inst, numJobs]⟩

-- The items, read through the jobs.
private theorem map_jobs :
    (List.finRange (numJobs (inst b xs).1)).map (fun j : Job b xs => xs.getD j 0) = xs := by
  apply List.ext_getElem (by simp [numJobs_inst])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  exact List.getD_eq_getElem _ _ h2

private theorem sum_jobs : ∑ j : Job b xs, xs.getD j 0 = xs.sum := by
  rw [Fin.sum_univ_def]
  exact congrArg List.sum map_jobs

end Facts

/-! ### Correctness of the scheduling instance -/

section Correctness

variable {b : ℕ} {xs : List ℕ}

-- A set `I` of jobs with item total `b` gives a schedule: the jobs of `I` form batch `0`, which
-- starts at `0` and completes at `1 + 2 * b`, on time; the others form batch `1`, which starts
-- there, and their weights total `2 * (2 * b - b) = 2 * b`.
private theorem feasible_of_set (hsum : xs.sum = 2 * b) (I : Finset (Job b xs))
    (hI : ∑ j ∈ I, xs.getD j 0 = b) :
    SerialBatchingWeightedLateJobsFeasible (inst b xs) := by
  have hrest : ∑ j ∈ Iᶜ, xs.getD j 0 = b := by
    have := Finset.sum_add_sum_compl I (fun j : Job b xs => xs.getD j 0)
    rw [sum_jobs, hsum, hI] at this
    omega
  let bt : Job b xs → ℕ := fun j => if j ∈ I then 0 else 1
  let S : ℕ → ℕ := fun k => if k = 0 then 0 else 1 + 2 * b
  have hfib : Finset.univ.filter (fun j => bt j = 0) = I := by
    ext j
    by_cases h : j ∈ I <;> simp [bt, h]
  have hzero : batchCompletion (inst b xs).1 bt S 0 = 1 + 2 * b := by
    rw [batchCompletion_eq, hfib, ← Finset.mul_sum, hI]
    simp only [S, ite_true]
  refine ⟨bt, S, ?_, ?_⟩
  · intro j j' hjj'
    have hj : bt j = 0 := by simp only [bt] at hjj' ⊢; split_ifs at hjj' ⊢ <;> omega
    have hj' : bt j' ≠ 0 := by omega
    rw [hj, hzero]
    simp [S, hj']
  · change ∑ j ∈ Finset.univ.filter
      (fun j => dueDate (inst b xs) j < completion (inst b xs).1 bt S j),
        weight (inst b xs).1 j ≤ 2 * b
    have hsub : Finset.univ.filter
        (fun j => dueDate (inst b xs) j < completion (inst b xs).1 bt S j) ⊆ Iᶜ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dueDate_eq, completion] at hj
      rw [Finset.mem_compl]
      intro hjI
      have : bt j = 0 := by simp [bt, hjI]
      rw [this, hzero] at hj
      omega
    calc _ ≤ ∑ j ∈ Iᶜ, weight (inst b xs).1 j := Finset.sum_le_sum_of_subset hsub
      _ = 2 * b := by simp only [weight_eq, ← Finset.mul_sum, hrest]

-- A schedule of late weight at most `2 * b`: the late jobs have item total at most `b`. The
-- batches holding an on-time job are disjoint intervals `[S k, S k + 1 + Σ p)` ending by
-- `2 * b + 1`, so if there are on-time jobs their processing times total at most `2 * b`, and the
-- on-time items total at most `b` too. The two totals make `2 * b`, so each is `b`.
private theorem set_of_feasible (hsum : xs.sum = 2 * b)
    (hf : SerialBatchingWeightedLateJobsFeasible (inst b xs)) :
    ∃ I : Finset (Job b xs), ∑ j ∈ I, xs.getD j 0 = b := by
  obtain ⟨bt, S, hsched, hw⟩ := hf
  replace hw : ∑ j ∈ Finset.univ.filter
      (fun j => dueDate (inst b xs) j < completion (inst b xs).1 bt S j),
        weight (inst b xs).1 j ≤ 2 * b := hw
  set O := Finset.univ.filter fun j : Job b xs => completion (inst b xs).1 bt S j ≤ 2 * b + 1
  set L := Finset.univ.filter fun j : Job b xs => ¬ completion (inst b xs).1 bt S j ≤ 2 * b + 1
  -- The late jobs.
  have hL : ∑ j ∈ L, xs.getD j 0 ≤ b := by
    have h : ∑ j ∈ L, weight (inst b xs).1 j ≤ 2 * b := by
      refine le_of_eq_of_le (Finset.sum_congr ?_ fun _ _ => rfl) hw
      ext j
      simp [L, dueDate_eq]
    simp only [weight_eq, ← Finset.mul_sum] at h
    omega
  -- The on-time jobs.
  have hO : ∑ j ∈ O, xs.getD j 0 ≤ b := by
    rcases O.eq_empty_or_nonempty with hO | hO
    · simp [hO]
    let B := O.image bt
    let fib : ℕ → ℕ := fun k => ∑ j ∈ Finset.univ.filter (fun j => bt j = k), 2 * xs.getD j 0
    have hbc (k : ℕ) : batchCompletion (inst b xs).1 bt S k = S k + 1 + fib k :=
      batchCompletion_eq bt S k
    let len : ℕ → ℕ := fun k => 1 + fib k
    have hmem (k : ℕ) (hk : k ∈ B) : ∃ j ∈ O, bt j = k := by simpa [B] using hk
    have hcap := FlowShop.capacity (idx := B) (t := S) (a := len) (lo := 0) (hi := 2 * b + 1)
      (fun _ _ => Nat.zero_le _)
      (by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := hmem k hk
        have := (Finset.mem_filter.mp hj).2
        rw [completion, hbc] at this
        simp only [len]
        omega)
      (by
        intro k hk k' hk' hkk'
        obtain ⟨j, -, rfl⟩ := hmem k hk
        obtain ⟨j', -, rfl⟩ := hmem k' hk'
        have := hsched j j' hkk'
        rw [hbc] at this
        exact Or.inl (by simp only [len]; omega))
    have hcard : 1 ≤ B.card := Finset.card_pos.mpr (hO.image bt)
    have hlen : B.sum len = B.card + ∑ k ∈ B, fib k := by
      simp only [len, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hfib : ∑ j ∈ O, 2 * xs.getD j 0 ≤ ∑ k ∈ B, fib k := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := O) (t := B) (g := bt)
        (fun j hj => Finset.mem_image_of_mem bt hj)]
      refine Finset.sum_le_sum fun k _ => ?_
      change _ ≤ ∑ j ∈ Finset.univ.filter (fun j => bt j = k), 2 * xs.getD j 0
      refine Finset.sum_le_sum_of_subset ?_
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    rw [← Finset.mul_sum] at hfib
    omega
  have hsplit : ∑ j ∈ O, xs.getD j 0 + ∑ j ∈ L, xs.getD j 0 = 2 * b := by
    rw [Finset.sum_filter_add_sum_filter_not, ← hsum]
    exact sum_jobs
  exact ⟨O, by omega⟩

private theorem inst_iff (hsum : xs.sum = 2 * b) :
    (WellFormed (inst b xs) ∧ SerialBatchingWeightedLateJobsFeasible (inst b xs)) ↔
      ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  rw [and_iff_right wellFormed_inst]
  have hnd := List.nodup_finRange (numJobs (inst b xs).1)
  have key := List.exists_sublist_map_sum_eq_iff _ hnd (fun j : Job b xs => xs.getD j 0) b
  rw [map_jobs] at key
  rw [key]
  constructor
  · intro hf
    obtain ⟨I, hI⟩ := set_of_feasible hsum hf
    exact ⟨I, fun j _ => List.mem_finRange j, hI⟩
  · rintro ⟨I, -, hI⟩
    exact feasible_of_set hsum I hI

end Correctness

/-! ### Writing the instance -/

section Writing

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit1)
open FlowShop.Reframe (doubleBits doubleBits_encodeNat)

-- The input `z` is the SUBSET SUM encoding: a frame holding `b`, then one frame per item.
-- One frame `g z p` per item frame `p` of `z`, by index.
private def perItem (g : List Bool → List Bool → List Bool) (z : List Bool) : List Bool :=
  (List.range (afterFrame z).length).flatMap fun i =>
    if frameLt (encodeNat i) (afterFrame z) then
      delimit (g z (frameAt (encodeNat i) (afterFrame z))) else []

-- The job `(2 * x, 2 * x)` of an item `x`, and the due date `2 * b + 1`.
private def jobBits (_ p : List Bool) : List Bool := delimit (doubleBits p) ++ doubleBits p

private def dueBits (z _ : List Bool) : List Bool := true :: firstFrame z

private def writer (z : List Bool) : List Bool :=
  delimit (delimit (encodeNat 1) ++ (delimit (perItem jobBits z) ++ doubleBits (firstFrame z))) ++
    perItem dueBits z

private theorem perItem_spec (g : List Bool → List Bool → List Bool) (xs : List ℕ) (b : ℕ) :
    perItem g (encodeSS xs b) =
      xs.flatMap fun x => delimit (g (encodeSS xs b) (encodeNat x)) := by
  have hitems : afterFrame (encodeSS xs b) = ((xs.map encodeNat).map delimit).flatten := by
    simp [encodeSS, List.flatMap, Function.comp_def]
  have hblocks : undelimitBlocks (afterFrame (encodeSS xs b)) = some (xs.map encodeNat) := by
    rw [hitems, undelimitBlocks_flatten_delimit]
  have hn : xs.length ≤ (afterFrame (encodeSS xs b)).length := by
    rw [show afterFrame (encodeSS xs b) = xs.flatMap (fun a => delimit (encodeNat a)) by
      simp [encodeSS]]
    exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
  unfold perItem
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  rw [hr, List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (xs.length + ·)).flatMap (fun i =>
      if frameLt (encodeNat i) (afterFrame (encodeSS xs b)) then
        delimit (g (encodeSS xs b) (frameAt (encodeNat i) (afterFrame (encodeSS xs b))))
      else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    simp [frameLt, hblocks, Computability.decode_encodeNat]
  rw [htail, List.append_nil]
  have hhead := Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs
    (fun x => delimit (g (encodeSS xs b) (encodeNat x)))
  rw [show xs.flatMap (fun x => delimit (g (encodeSS xs b) (encodeNat x))) =
    (xs.map fun x => delimit (g (encodeSS xs b) (encodeNat x))).flatten from rfl, ← hhead]
  refine congrArg List.flatten (List.map_congr_left ?_)
  intro i hi
  have hi' : i < xs.length := List.mem_range.mp hi
  simp [frameLt, frameAt, hblocks, Computability.decode_encodeNat, hi']

private theorem writer_spec (xs : List ℕ) (b : ℕ) :
    writer (encodeSS xs b) = bitEncode (inst b xs) := by
  have hb : firstFrame (encodeSS xs b) = encodeNat b := by simp [encodeSS]
  have hjobs : perItem jobBits (encodeSS xs b) =
      bitEncode (xs.map fun x => (2 * x, 2 * x)) := by
    rw [perItem_spec, bitEncode_eq_flatMap, List.flatMap_map]
    simp only [jobBits, doubleBits_encodeNat]
    rfl
  have hdues : perItem dueBits (encodeSS xs b) = bitEncode (xs.map fun _ => 2 * b + 1) := by
    rw [perItem_spec, bitEncode_eq_flatMap, List.flatMap_map]
    simp only [dueBits, hb, ← encodeNat_bit1]
    rfl
  have hpair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (c : β) :
      bitEncode (a, c) = delimit (bitEncode a) ++ bitEncode c := rfl
  unfold writer
  rw [hjobs, hdues, hb, doubleBits_encodeNat]
  simp only [inst, hpair, BinaryNatEncoding.bitEncode_nat]

private theorem polyPerItem {g : List Bool → List Bool → List Bool}
    (hg : ∀ {u v : List Bool → List Bool}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => g (u s) (v s)) :
    IsPolyTime (perItem g) := by
  have hidx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
    simpa using (PolyCount.length polyFirstFrame).binary
  have hitems := polyAfterFrame.comp polyAfterFrame
  have hat := polyFrameAt hidx hitems
  have hlt := polyFrameLt hidx hitems
  have hbody := polyIte hlt ((hg polyAfterFrame hat).comp polyDelimit) (polyConst [])
  exact polyFlatMapRange (n := fun z => (afterFrame z).length)
    (PolyCount.length polyAfterFrame) (by simpa [Function.comp_def] using hbody)

private theorem polyDouble {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => doubleBits (u s) := by
  have h (p : List Bool) : doubleBits p = if p.isEmpty then [] else [false] ++ p := by
    cases p <;> rfl
  simp only [h]
  exact polyIte (hu.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) hu)

private theorem polyWriter : IsPolyTime writer := by
  have hjob := polyPerItem (g := jobBits)
    (fun _ hv => polyAppend ((polyDouble hv).comp polyDelimit) (polyDouble hv))
  have hdue := polyPerItem (g := dueBits)
    (fun hu _ => polyAppend (polyConst [true]) (hu.comp polyFirstFrame))
  exact polyPack (polyAppend (polyConst (delimit (encodeNat 1)))
    (polyPack hjob (polyDouble polyFirstFrame))) hdue

end Writing

-- PARTITION reduces to the problem: the PARTITION-to-SUBSET-SUM map doubles every item and
-- takes the total as the target, and the writer builds the scheduling instance from it.
private theorem partitionDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed partitionDec serialBatchingWeightedLateJobsDec := by
  classical
  have valid := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
    Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat (fun x => x)
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIte valid
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyWriter)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []), fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some as =>
    have total : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    simp only [partitionDec, h, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, writer_spec, serialBatchingWeightedLateJobsDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, inst_iff total,
      feasible_iff_doubled_sublist]

/-- **SAT reduces to SERIAL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|s-batch|∑ w_i U_i`).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Kovalyov (1996); Karp (1972). -/
public theorem satDec_polyManyOneRed_serialBatchingWeightedLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec serialBatchingWeightedLateJobsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

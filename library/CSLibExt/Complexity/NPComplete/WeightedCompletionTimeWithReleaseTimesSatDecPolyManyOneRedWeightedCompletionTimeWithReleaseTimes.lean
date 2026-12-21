/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# SAT reduces to weighted completion time with release times

The reduction goes through PARTITION. Each positive entry gives a job whose length and weight
are twice the entry. A unit-length job of weight two is released at half the total length of
the other jobs. Removing idle time gives a baseline completion cost computed with the job
lengths as weights. The extra weight on the unit job forces it to start at its release time
with no idle time before it, so the preceding jobs encode a balanced partition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

open Finset Partition
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private def packed {n : ℕ} (l key : Fin n → ℕ) (A : Finset (Fin n)) (t : Fin n) : ℕ :=
  ∑ j ∈ A.filter (fun j => key j < key t), l j

private theorem packed_schedule {n : ℕ} {l key : Fin n → ℕ}
    (hl : ∀ t, 0 < l t) (hk : Function.Injective key) :
    IsOneProcessorSchedule l (packed l key univ) := by
  have finish {s t : Fin n} (h : key s < key t) :
      packed l key univ s + l s ≤ packed l key univ t := by
    have hm : s ∉ univ.filter (fun j => key j < key s) := by simp
    rw [packed, ← add_comm, ← sum_insert hm, packed]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans h⟩
  constructor
  · intro s t h
    rcases lt_trichotomy (key s) (key t) with hlt | he | hgt
    · have := finish hlt
      have := hl s
      omega
    · exact hk he
    · have := finish hgt
      have := hl t
      omega
  · intro t s h
    rcases lt_trichotomy (key s) (key t) with hlt | he | hgt
    · exact finish hlt
    · exact (lt_irrefl _ (hk he ▸ h)).elim
    · have := finish hgt
      omega

private theorem packed_le {n : ℕ} {l σ : Fin n → ℕ} (hs : IsOneProcessorSchedule l σ)
    (t : Fin n) : packed l σ univ t ≤ σ t := by
  have load (A : Finset (Fin n)) (u : ℕ) (hu : ∀ j ∈ A, σ j + l j ≤ u) :
      ∑ j ∈ A, l j ≤ u := by
    induction A using Finset.induction_on_max_value σ generalizing u with
    | empty => simp
    | insert j A hnot hmax ih =>
      have hbefore (i) (hi : i ∈ A) : σ i + l i ≤ σ j :=
        hs.2 j i ((hmax i hi).lt_of_ne fun he => hnot (hs.1 he ▸ hi))
      rw [sum_insert hnot]
      have := ih (σ j) hbefore
      have := hu j (mem_insert_self _ _)
      omega
  exact load _ _ fun j hj => hs.2 t j (mem_filter.mp hj).2

private theorem packed_cost {n : ℕ} (l key : Fin n → ℕ) (hk : Function.Injective key)
    (A : Finset (Fin n)) :
    2 * (∑ t ∈ A, l t * (packed l key A t + l t)) =
      (∑ t ∈ A, l t) ^ 2 + ∑ t ∈ A, (l t) ^ 2 := by
  induction A using Finset.induction_on_max_value key with
  | empty => simp
  | insert t A hnot hmax ih =>
    have ht : packed l key (insert t A) t = ∑ j ∈ A, l j := by
      unfold packed
      rw [filter_insert]
      simp only [lt_self_iff_false, ite_false]
      rw [filter_eq_self.mpr]
      exact fun j hj => (hmax j hj).lt_of_ne fun he => hnot (hk he ▸ hj)
    have hold (j) (hj : j ∈ A) : packed l key (insert t A) j = packed l key A j := by
      unfold packed
      rw [filter_insert, ite_eq_right (not_lt_of_ge (hmax j hj))]
    rw [sum_insert hnot, sum_insert hnot, sum_insert hnot, ht,
      sum_congr rfl (fun j hj => congrArg (fun p => l j * (p + l j)) (hold j hj))]
    calc
      _ = (∑ j ∈ A, l j) ^ 2 + (∑ j ∈ A, (l j) ^ 2) +
          2 * (l t * ((∑ j ∈ A, l j) + l t)) := by rw [Nat.mul_add, ih]; ac_rfl
      _ = _ := by ring

private def lengths (xs : List ℕ) : List ℕ :=
  (xs.map (2 * ·)).filter (· != 0)

private theorem lengths_cons (x : ℕ) (xs : List ℕ) :
    lengths (x :: xs) = if x = 0 then lengths xs else 2 * x :: lengths xs := by
  rw [lengths, List.map_cons, List.filter_cons]
  by_cases hx : x = 0
  · simp [hx, lengths]
  · have h : (2 * x != 0) = true := bne_iff_ne.mpr (by omega)
    simp [h, hx, lengths]

private theorem lengths_sums (xs : List ℕ) :
    (lengths xs).sum = 2 * xs.sum ∧
      ((lengths xs).map (· ^ 2)).sum = 4 * (xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp [lengths]
  | cons x xs ih =>
    rw [lengths_cons]
    by_cases h : x = 0
    · simpa [h] using ih
    · rw [ite_eq_right h]
      simp only [List.map_cons, List.sum_cons]
      rw [ih.1, ih.2]
      constructor <;> ring

private theorem pick_lengths (xs : List ℕ) :
    PartitionFeasible xs ↔ ∃ ys : List ℕ, ys.Sublist (lengths xs) ∧ ys.sum = xs.sum := by
  rw [feasible_iff_doubled_sublist]
  simp only [lengths, mul_comm _ 2]
  constructor
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys.filter (· != 0), hy.filter _, (List.sum_filter_bne_zero ys).trans he⟩
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys, hy.trans List.filter_sublist, he⟩

private def regularJob (a : ℕ) : ℕ × ℕ × ℕ := (a, 0, a)

private def bound (s q : ℕ) : ℕ := 2 * s ^ 2 + 2 * q + 3 * s + 2

private abbrev target (xs : List ℕ) : WeightedCompletionTimeWithReleaseTimesInstance :=
  ((1, xs.sum, 2) :: (lengths xs).map regularJob, bound xs.sum (xs.map (· ^ 2)).sum)

private theorem target_wellFormed (xs : List ℕ) : WellFormed (target xs) := by
  refine ⟨?_, by unfold target bound; omega⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · change 0 < 1 ∧ 0 < 2
    decide
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have ha' : a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
    exact ⟨Nat.pos_of_ne_zero ha', Nat.pos_of_ne_zero ha'⟩

private theorem target_correct (xs : List ℕ) :
    PartitionFeasible xs ↔ WeightedCompletionTimeWithReleaseTimesFeasible (target xs) := by
  let n := ((lengths xs).map regularJob).length
  let l : Fin (n + 1) → ℕ := taskLength (target xs)
  let w (t : Fin n) := l t.succ
  let s := xs.sum
  let q := (xs.map (· ^ 2)).sum
  let base := 2 * s ^ 2 + 2 * q + 2 * s + 1
  have lzero : l 0 = 1 := rfl
  have hpos (t : Fin (n + 1)) : 0 < l t :=
    ((target_wellFormed xs).1 _ (List.get_mem (target xs).1 t)).1
  have hlist : (List.finRange n).map w = lengths xs := by
    change (List.finRange n).map (Prod.fst ∘ ((lengths xs).map regularJob).get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get, List.map_map]
    exact List.map_id _
  have hsum : ∑ t, l t = 1 + 2 * s := by
    rw [Fin.sum_univ_succ, lzero, ← Fin.sum_ofFn, List.ofFn_eq_map]
    change 1 + ((List.finRange n).map w).sum = _
    rw [hlist, (lengths_sums xs).1]
  have hsq : ∑ t, (l t) ^ 2 = 1 + 4 * q := by
    rw [Fin.sum_univ_succ, lzero, ← Fin.sum_ofFn, List.ofFn_eq_map]
    change 1 + ((List.finRange n).map ((· ^ 2) ∘ w)).sum = _
    rw [← List.map_map, hlist, (lengths_sums xs).2]
  have hbase (key : Fin (n + 1) → ℕ) (hk : Function.Injective key) :
      ∑ t, l t * (packed l key univ t + l t) = base := by
    have h := packed_cost l key hk univ
    rw [hsum, hsq] at h
    have e : (1 + 2 * s) ^ 2 + (1 + 4 * q) = 2 * base := by dsimp [base]; ring
    omega
  have hcost (σ : Fin (n + 1) → ℕ) :
      (∑ t : Fin (n + 1), weight (target xs) t * (σ t + l t)) =
        2 * (σ 0 + 1) + ∑ t : Fin n, w t * (σ t.succ + w t) := by
    rw [Fin.sum_univ_succ]
    change 2 * (σ 0 + 1) + (∑ t : Fin n, weight (target xs) t.succ * (σ t.succ + w t)) = _
    congr 1
    apply sum_congr rfl
    intro t _
    have hw : weight (target xs) t.succ = w t := by
      change (((lengths xs).map regularJob).get t).2.2 =
        (((lengths xs).map regularJob).get t).1
      simp [regularJob]
    rw [hw]
  have hreleases (σ : Fin (n + 1) → ℕ) :
      (∀ t, releaseTime (target xs) t ≤ σ t) ↔ s ≤ σ 0 := by
    refine ⟨fun h => h 0, fun h => Fin.cases h (fun t => ?_)⟩
    change (((lengths xs).map regularJob).get t).2.1 ≤ σ t.succ
    simp [regularJob]
  have pick : PartitionFeasible xs ↔ ∃ A : Finset (Fin n), ∑ t ∈ A, w t = s := by
    rw [pick_lengths, ← hlist, List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)]
    simp [s]
  rw [pick]
  change _ ↔ ∃ σ : Fin (n + 1) → ℕ, IsOneProcessorSchedule l σ ∧
    (∀ t : Fin (n + 1), releaseTime (target xs) t ≤ σ t) ∧
    (∑ t : Fin (n + 1), weight (target xs) t * (σ t + l t)) ≤ bound s q
  constructor
  · rintro ⟨A, hA⟩
    let key : Fin (n + 1) → ℕ :=
      Fin.cases (n + 1) (fun t => if t ∈ A then t.val else n + 2 + t.val)
    have hk : Function.Injective key := by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · simp
      · simp only [key, Fin.cases_zero, Fin.cases_succ]
        have := j.isLt
        split <;> omega
      · simp only [key, Fin.cases_zero, Fin.cases_succ]
        have := i.isLt
        split <;> omega
      · simp only [key, Fin.cases_succ, Fin.succ_inj]
        have := i.isLt
        have := j.isLt
        intro h
        apply Fin.ext
        split at h <;> split at h <;> omega
    let σ := packed l key univ
    have hzero : σ 0 = s := by
      change (∑ t ∈ univ.filter (fun t => key t < key 0), l t) = s
      rw [sum_filter, Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
      have he (t : Fin n) : key t.succ < key 0 ↔ t ∈ A := by
        simp only [key, Fin.cases_succ, Fin.cases_zero]
        by_cases ht : t ∈ A
        · rw [ite_eq_left ht]
          exact iff_of_true (Nat.lt_succ_of_lt t.isLt) ht
        · rw [ite_eq_right ht]
          exact iff_of_false (by omega) ht
      simp_rw [he]
      rwa [sum_ite_mem, univ_inter]
    have hb := hbase key hk
    change (∑ t, l t * (σ t + l t)) = base at hb
    rw [Fin.sum_univ_succ, lzero, one_mul] at hb
    refine ⟨σ, packed_schedule hpos hk, (hreleases _).mpr hzero.ge, ?_⟩
    rw [hcost, hzero]
    rw [hzero] at hb
    change (s + 1) + (∑ t : Fin n, w t * (σ t.succ + w t)) = base at hb
    unfold bound
    dsimp only [base] at hb
    omega
  · rintro ⟨σ, hσ, hr, hc⟩
    let τ := packed l σ univ
    have hb := hbase σ hσ.1
    change (∑ t, l t * (τ t + l t)) = base at hb
    rw [Fin.sum_univ_succ, lzero, one_mul] at hb
    change (τ 0 + 1) + (∑ t : Fin n, w t * (τ t.succ + w t)) = base at hb
    have ht : τ 0 ≤ σ 0 := packed_le hσ 0
    have htail : ∑ t : Fin n, w t * (τ t.succ + w t) ≤
        ∑ t : Fin n, w t * (σ t.succ + w t) :=
      sum_le_sum fun t _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (packed_le hσ _) _)
    change (∑ t : Fin (n + 1), weight (target xs) t * (σ t + l t)) ≤ bound s q at hc
    rw [hcost] at hc
    have hr' := (hreleases σ).mp hr
    have hz : τ 0 = s := by
      unfold bound at hc
      dsimp only [base] at hb
      omega
    refine ⟨univ.filter (fun t => σ t.succ < σ 0), ?_⟩
    change (∑ t ∈ univ.filter (fun t => σ t < σ 0), l t) = s at hz
    rwa [sum_filter, Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add, ← sum_filter] at hz

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe)
open Cslib.Complexity (isPolyTime_id)

private def jobChunk (a : ℕ) : Bits :=
  if a = 0 then [] else
    delimit (delimit (encodeNat (2 * a)) ++ (delimit (encodeNat 0) ++ encodeNat (2 * a)))

private theorem polyJobChunk : IsPolyTime (fun p => jobChunk (decodeNat p)) := by
  have hd := polyEncodeAdd isPolyTime_id isPolyTime_id
  have hp := ((polyPack hd (polyPack (polyConst (encodeNat 0)) hd)).comp polyDelimit)
  have hz := polyNatEq isPolyTime_id (polyConst (encodeNat 0))
  simpa only [jobChunk, id_eq, Computability.decode_encodeNat, decide_eq_true_eq,
    two_mul, Function.comp_apply] using polyIte hz (polyConst []) hp

-- The extra framing on the unread input pays for growth of the three accumulators.
private def pad (p : Bits) : Bits := delimit (delimit p ++ []) ++ []

private def state (p u q j : Bits) : Bits := delimit (pad p) ++ (delimit u ++ (delimit q ++ j))

private def pending (b : Bits) : Bits := firstFrame (firstFrame (firstFrame b))

private def sumBits (b : Bits) : Bits := firstFrame (afterFrame b)

private def squareBits (b : Bits) : Bits := firstFrame (afterFrame (afterFrame b))

private def jobBits (b : Bits) : Bits := afterFrame (afterFrame (afterFrame b))

private theorem polyState {p u q j : Bits → Bits} (hp : IsPolyTime p) (hu : IsPolyTime u)
    (hq : IsPolyTime q) (hj : IsPolyTime j) :
    IsPolyTime (fun b => state (p b) (u b) (q b) (j b)) :=
  polyPack (polyPack (polyPack hp (polyConst [])) (polyConst [])) (polyPack hu (polyPack hq hj))

private def next (b : Bits) : Bits :=
  let a := decodeNat (firstFrame (pending b))
  state (afterFrame (pending b)) (encodeNat (decodeNat (sumBits b) + a))
    (encodeNat (decodeNat (squareBits b) + a * a)) (jobBits b ++ jobChunk a)

private theorem polyPending : IsPolyTime pending :=
  (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame

private theorem polyNext : IsPolyTime next := by
  have ha := polyPending.comp polyFirstFrame
  have hu : IsPolyTime sumBits := polyAfterFrame.comp polyFirstFrame
  have hq : IsPolyTime squareBits := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj : IsPolyTime jobBits := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  unfold next
  simpa only [Function.comp_apply, decode_encodeNat] using
    polyState (polyPending.comp polyAfterFrame) (polyEncodeAdd hu ha)
      (polyEncodeAdd hq (polyEncodeMul ha ha)) (polyAppend hj (ha.comp polyJobChunk))

private def headroom (b : Bits) : Bits := b ++ List.replicate 24 false

-- The length check bounds the iterator even when supplied an arbitrary, malformed state.
private def step (b : Bits) : Bits :=
  if (pending b).isEmpty then b else
    if decide ((next b).length ≤ (headroom b).length) then next b else b

private theorem polyStep : IsPolyTime step :=
  polyIte (polyPending.comp polyIsEmpty) isPolyTime_id
    (polyIte ((polyPair (polyAppend isPolyTime_id (polyConst (List.replicate 24 false)))
      polyNext).comp polyLengthLe) polyNext isPolyTime_id)

private theorem step_length (b : Bits) : (step b).length ≤ b.length + 24 := by
  unfold step
  split
  · omega
  · split
    · rename_i h
      simpa [headroom] using h
    · omega

private theorem size_add_bound (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  have h (a b : ℕ) : a < 2 ^ a.size * 2 ^ b.size :=
    (Nat.lt_size_self a).trans_le (by
      calc
        2 ^ a.size = 2 ^ a.size * 1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr (Nat.two_pow_pos _)))
  rw [Nat.size_le, pow_succ, pow_add]
  have h' := h b a
  rw [mul_comm] at h'
  have h'' := h a b
  omega

private theorem size_square_bound (a : ℕ) : (a * a).size ≤ 2 * a.size := by
  rw [two_mul, Nat.size_le, pow_add]
  exact Nat.mul_self_lt_mul_self (Nat.lt_size_self a)

private theorem chunk_length (a : ℕ) : (jobChunk a).length ≤ 6 * a.size + 11 := by
  have hd : (2 * a).size ≤ a.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self a
    omega
  unfold jobChunk
  split
  · simp
  · change (delimit (delimit (encodeNat (2 * a)) ++
      (delimit (encodeNat 0) ++ encodeNat (2 * a)))).length ≤ _
    simp only [length_delimit, List.length_append,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_zero]
    omega

private theorem step_cons (x : ℕ) (xs : List ℕ) (u q : ℕ) (j : Bits) :
    step (state (bitEncode (x :: xs)) (encodeNat u) (encodeNat q) j) =
      state (bitEncode xs) (encodeNat (u + x)) (encodeNat (q + x * x)) (j ++ jobChunk x) := by
  change step (state (delimit (encodeNat x) ++ bitEncode xs) (encodeNat u) (encodeNat q) j) = _
  have hp : (delimit (encodeNat x) ++ bitEncode xs).isEmpty = false := by
    cases encodeNat x <;> simp [delimit]
  have hn :
      next (state (delimit (encodeNat x) ++ bitEncode xs) (encodeNat u) (encodeNat q) j) =
        state (bitEncode xs) (encodeNat (u + x)) (encodeNat (q + x * x)) (j ++ jobChunk x) := by
    simp only [next, pending, state, pad, sumBits, squareBits, jobBits, firstFrame_delimit,
      afterFrame_delimit, decode_encodeNat]
  have hlen :
      (next (state (delimit (encodeNat x) ++ bitEncode xs) (encodeNat u) (encodeNat q) j)).length ≤
        (headroom (state (delimit (encodeNat x) ++ bitEncode xs)
          (encodeNat u) (encodeNat q) j)).length := by
    rw [hn]
    simp only [headroom, state, pad, List.length_append, length_delimit, List.length_nil,
      List.length_replicate, MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    have hu := size_add_bound u x
    have hq := size_add_bound q (x * x)
    have hs := size_square_bound x
    have hj := chunk_length x
    omega
  have hem :
      (pending (state (delimit (encodeNat x) ++ bitEncode xs)
        (encodeNat u) (encodeNat q) j)).isEmpty = false := by
    simpa only [pending, state, pad, firstFrame_delimit] using hp
  simpa [step, hem, hlen] using hn

private theorem jobChunks (x : ℕ) (xs : List ℕ) :
    bitEncode ((lengths (x :: xs)).map regularJob) =
      jobChunk x ++ bitEncode ((lengths xs).map regularJob) := by
  rw [lengths_cons]
  by_cases hx : x = 0
  · simp [hx, jobChunk]
  · rw [ite_eq_right hx, jobChunk, ite_eq_right hx]
    rfl

private theorem step_iterate (xs : List ℕ) (u q : ℕ) (j : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    step^[k] (state (bitEncode xs) (encodeNat u) (encodeNat q) j) =
      state [] (encodeNat (u + xs.sum)) (encodeNat (q + (xs.map (· ^ 2)).sum))
        (j ++ bitEncode ((lengths xs).map regularJob)) := by
  induction xs generalizing u q j k with
  | nil =>
    have hfix : step (state [] (encodeNat u) (encodeNat q) j) =
        state [] (encodeNat u) (encodeNat q) j := by
      simp only [step, pending, state, pad, firstFrame_delimit, List.isEmpty_nil, ite_true]
    change step^[k] (state [] (encodeNat u) (encodeNat q) j) =
      state [] (encodeNat u) (encodeNat q) (j ++ [])
    rw [Function.iterate_fixed hfix, List.append_nil]
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, step_cons, ih _ _ _ _ (by simpa using hk), jobChunks]
      simp only [List.sum_cons, List.map_cons, List.append_assoc, Nat.add_assoc, pow_two]

private def finish (b : Bits) : Bits :=
  let separator := delimit (encodeNat 1) ++ (delimit (sumBits b) ++ encodeNat 2)
  delimit (delimit separator ++ jobBits b) ++
    encodeNat (bound (decodeNat (sumBits b)) (decodeNat (squareBits b)))

private theorem polyFinish : IsPolyTime finish := by
  have hu : IsPolyTime sumBits := polyAfterFrame.comp polyFirstFrame
  have hq : IsPolyTime squareBits := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj : IsPolyTime jobBits := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hTwo := polyConst (encodeNat 2)
  have hThree := polyConst (encodeNat 3)
  have hOne := polyConst (encodeNat 1)
  have hu2 := polyEncodeMul hTwo hu
  have hk := polyEncodeAdd
    (polyEncodeMul hu (polyEncodeAdd hu2 hThree))
    (polyEncodeMul hTwo (polyEncodeAdd hq hOne))
  have hbound : IsPolyTime (fun b => encodeNat (bound (decodeNat (sumBits b))
      (decodeNat (squareBits b)))) := by
    convert hk using 2 with b
    simp only [bound, decode_encodeNat]
    apply congrArg encodeNat
    ring
  exact polyPack (polyPack (polyPack hOne (polyPack hu hTwo)) hj) hbound

private theorem target_machine : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ xs, f (bitEncode xs) = bitEncode (target xs) := by
  have hi := polyStep.iterate 72 fun b => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_length b
    omega
  let init (b : Bits) := state b (encodeNat 0) (encodeNat 0) []
  have hinit : IsPolyTime init :=
    polyState isPolyTime_id (polyConst (encodeNat 0)) (polyConst (encodeNat 0)) (polyConst [])
  refine ⟨_, (hinit.comp hi).comp polyFinish, fun xs => ?_⟩
  have hlen : xs.length ≤ (bitEncode xs).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      change xs.length + 1 ≤ (delimit (encodeNat x) ++ bitEncode xs).length
      simp only [List.length_append, length_delimit]
      omega
  change finish (step^[(bitEncode (init (bitEncode xs))).length + 1] (init (bitEncode xs))) = _
  rw [step_iterate xs 0 0 [] _ (by
    simp only [init, length_bitEncode_bits, state, pad, length_delimit, List.length_append]
    omega)]
  simp only [Nat.zero_add, List.nil_append, finish, sumBits, squareBits, jobBits, state,
    afterFrame_delimit, firstFrame_delimit, decode_encodeNat]
  have encodeJobs (a r w k : ℕ) (jobs : List (ℕ × ℕ × ℕ)) :
      delimit (delimit (delimit (encodeNat a) ++ (delimit (encodeNat r) ++ encodeNat w)) ++
        bitEncode jobs) ++ encodeNat k = bitEncode ((a, r, w) :: jobs, k) := rfl
  exact encodeJobs 1 xs.sum 2 _ _

/-- **SAT reduces to SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann (2000), MINIMUM SEQUENCING WITH RELEASE
TIMES; Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 4(a). -/
public theorem satDec_polyManyOneRed_weightedCompletionTimeWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weightedCompletionTimeWithReleaseTimesDec := by
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, ef⟩ := target_machine
  have canon (x : Bits) : ∃ xs : List ℕ, reduceFromSubsetSum x = bitEncode xs := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  refine ⟨fun x => f (reduceFromSubsetSum (g x)),
    (hg.comp HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hf, fun x => ?_⟩
  obtain ⟨xs, hx⟩ := canon (g x)
  change Cslib.CookLevin.satDec x =
    weightedCompletionTimeWithReleaseTimesDec (f (reduceFromSubsetSum (g x)))
  rw [eg, reduceFromSubsetSum_correct, hx, ef, Bool.eq_iff_iff, partitionDec_bitEncode]
  simp [weightedCompletionTimeWithReleaseTimesDec, target_wellFormed, target_correct]

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

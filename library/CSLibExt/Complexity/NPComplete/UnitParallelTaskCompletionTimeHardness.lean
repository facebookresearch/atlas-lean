/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to unit-time parallel-task scheduling with a total completion time bound

Use the library reductions through SUBSET-SUM to PARTITION. For the resulting nonempty list
of `n` weights of sum `S`, append `n` zeros and add `B = S + 1` to each of the `2n` entries.
Take half the total size (rounded down) as processor capacity. At most `n` tasks can start at
zero, so a total completion time of at most `3n` forces two batches of `n` tasks, each filling
the capacity. Removing the offsets and the padding recovers a partition of the input.

The construction here works directly on binary numbers. The sum field of the library map
from PARTITION to SUBSET-SUM supplies both whole-list sums and the additions in a bounded
loop over the frames. The loop budget is quadratic in the length of the pending bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

open EqualCardinalityPartition (EqualCardinalityPartitionFeasible)
open Finset

/-! ### Two batches of equal size and weight -/

-- Select positions, not distinct sizes: equal entries may go to different batches.
private theorem balanced_iff (w : List ℕ) (n : ℕ) (hw : w.length = 2 * n) :
    EqualCardinalityPartitionFeasible w ↔
      ∃ u : Finset (Fin w.length), u.card = n ∧ (∑ j ∈ u, w.get j) * 2 = w.sum := by
  constructor
  · rintro ⟨l, hl, hc, hs⟩
    rw [← List.map_get_finRange w] at hl
    obtain ⟨js, hjs, rfl⟩ := List.sublist_map_iff.mp hl
    have hnd := (List.nodup_finRange _).sublist hjs
    rw [List.length_map] at hc
    exact ⟨js.toFinset, by rw [List.toFinset_card_of_nodup hnd]; omega,
      by rwa [List.sum_toFinset _ hnd]⟩
  · rintro ⟨u, hu, hs⟩
    let js := (List.finRange w.length).filter (· ∈ u)
    have hjs : js.Sublist (List.finRange w.length) := List.filter_sublist
    have hnd := (List.nodup_finRange _).sublist hjs
    have he : js.toFinset = u := by ext; simp [js]
    have hsub := hjs.map w.get
    rw [List.map_get_finRange] at hsub
    refine ⟨js.map w.get, hsub, ?_, ?_⟩
    · rw [List.length_map, ← List.toFinset_card_of_nodup hnd, he, hu, hw]
    · rwa [← List.sum_toFinset _ hnd, he]

-- Every job outside the first batch costs at least one extra unit. If `n` is the limit
-- on both the first batch and the sum of all start times, no job can start after time one.
private theorem first_batch {w : List ℕ} {n : ℕ} (hw : w.length = 2 * n)
    (s : Fin w.length → ℕ) (ht : ∑ j, (s j + 1) ≤ 3 * n)
    (hc : (univ.filter fun j => s j = 0).card ≤ n) :
    let u := univ.filter fun j => s j = 0
    u.card = n ∧ ∀ j ∈ uᶜ, s j = 1 := by
  let u := univ.filter fun j => s j = 0
  change u.card ≤ n at hc
  have hpos : ∀ j ∈ uᶜ, 1 ≤ s j := by
    intro j hj
    exact Nat.pos_of_ne_zero (by simpa [u] using hj)
  have hone : (∑ _j ∈ uᶜ, (1 : ℕ)) = 2 * n - u.card := by simp [card_compl, hw]
  have hl := sum_le_sum hpos
  have hu : ∑ j ∈ uᶜ, s j ≤ n := by
    have := sum_le_sum_of_subset (f := s) (subset_univ uᶜ)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, hw, smul_eq_mul,
      mul_one] at ht
    omega
  exact ⟨by change u.card = n; omega, fun j hj =>
    ((sum_eq_sum_iff_of_le hpos).mp (by omega) j hj).symm⟩

-- Assign the two halves to start times zero and one. The capacity checks also imply
-- the individual upper bounds required for well-formedness.
private theorem schedule_of_halves {w : List ℕ} {n : ℕ} (hn : 0 < n) (hw : w.length = 2 * n)
    (hpos : ∀ a ∈ w, 0 < a) (u : Finset (Fin w.length)) (hu : u.card = n)
    (hs : (∑ j ∈ u, w.get j) * 2 = w.sum) :
    WellFormed (w.sum / 2, w, 3 * n) ∧
      UnitParallelTaskCompletionTimeFeasible (w.sum / 2, w, 3 * n) := by
  let s : Fin w.length → ℕ := fun j => if j ∈ uᶜ then 1 else 0
  have hcap (t : ℕ) : ∑ j ∈ univ.filter (fun j => s j = t), w.get j ≤ w.sum / 2 := by
    have htotal := sum_add_sum_compl u w.get
    rw [← List.sum_ofFn, List.ofFn_get] at htotal
    by_cases h : t = 0
    · have he : (univ.filter fun j => s j = t) = u := by ext; simp [s, h]
      rw [he]; omega
    · have hsub : (univ.filter fun j => s j = t) ⊆ uᶜ := by
        intro j hj
        by_contra hj'
        exact h ((mem_filter.mp hj).2.symm.trans (ite_eq_right hj'))
      exact (sum_le_sum_of_subset (f := w.get) hsub).trans (by omega)
  have fits (j : Fin w.length) : w.get j ≤ w.sum / 2 := by
    apply le_trans _ (hcap (s j))
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ j, rfl⟩)
  refine ⟨⟨?_, ?_, Nat.mul_pos (by decide) hn⟩, s, hcap, ?_⟩
  · let j : Fin w.length := ⟨0, by omega⟩
    exact (hpos _ (w.get_mem j)).trans_le (fits j)
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨hpos _ ha, fits j⟩
  · change ∑ j : Fin w.length, (s j + 1) ≤ 3 * n
    rw [sum_add_distrib]
    simp only [s, sum_boole, filter_mem_eq_inter, univ_inter, card_compl, Fintype.card_fin,
      hu, hw, Nat.cast_id, sum_const, card_univ, smul_eq_mul, mul_one]
    omega

private theorem two_batches (w : List ℕ) (n B : ℕ) (hn : 0 < n) (hw : w.length = 2 * n)
    (hB : 0 < B) (hmin : ∀ a ∈ w, B ≤ a) (hmax : w.sum / 2 < (n + 1) * B) :
    WellFormed (w.sum / 2, w, 3 * n) ∧
      UnitParallelTaskCompletionTimeFeasible (w.sum / 2, w, 3 * n) ↔
      EqualCardinalityPartitionFeasible w := by
  have total (u : Finset (Fin w.length)) :
      (∑ j ∈ u, w.get j) + (∑ j ∈ uᶜ, w.get j) = w.sum := by
    rw [sum_add_sum_compl, ← List.sum_ofFn, List.ofFn_get]
  rw [balanced_iff w n hw]
  constructor
  · rintro ⟨-, s, hcap, ht⟩
    change Fin w.length → ℕ at s
    change ∀ t, ∑ j ∈ univ.filter (fun j => s j = t), w.get j ≤ w.sum / 2 at hcap
    let u := univ.filter fun j => s j = 0
    have hzero : ∑ j ∈ u, w.get j ≤ w.sum / 2 := hcap 0
    have hc : u.card ≤ n := by
      have h : u.card * B ≤ ∑ j ∈ u, w.get j := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun j _ => hmin _ (w.get_mem j)
      by_contra! hlt
      exact hmax.not_ge ((Nat.mul_le_mul_right B hlt).trans (h.trans hzero))
    obtain ⟨he, hone⟩ := first_batch hw s ht hc
    have hrest : ∑ j ∈ uᶜ, w.get j ≤ w.sum / 2 :=
      (sum_le_sum_of_subset (fun j hj => mem_filter.mpr ⟨mem_univ j, hone j hj⟩)).trans (hcap 1)
    exact ⟨u, he, by have := total u; omega⟩
  · rintro ⟨u, hu, hs⟩
    exact schedule_of_halves hn hw (fun a ha => hB.trans_le (hmin a ha)) u hu hs

/-! ### From a nonempty PARTITION instance to the two batches -/

private def jobs (xs : List ℕ) : List ℕ :=
  (xs ++ List.replicate xs.length 0).map (fun a => xs.sum + 1 + a)

private theorem jobs_correct (xs : List ℕ) (hne : xs ≠ []) :
    WellFormed ((jobs xs).sum / 2, jobs xs, 3 * xs.length) ∧
      UnitParallelTaskCompletionTimeFeasible ((jobs xs).sum / 2, jobs xs, 3 * xs.length) ↔
      Partition.PartitionFeasible xs := by
  let B := xs.sum + 1
  have hlen : (jobs xs).length = 2 * xs.length := by simp [jobs, two_mul]
  have hsum (ys : List ℕ) : (ys.map (fun a => B + a)).sum = ys.length * B + ys.sum := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    simp
  have ht : (jobs xs).sum = 2 * xs.length * B + xs.sum := by
    unfold jobs
    rw [hsum]
    simp [two_mul]
  have hmin : ∀ a ∈ jobs xs, B ≤ a := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact Nat.le_add_right _ _
  have hmax : (jobs xs).sum / 2 < (xs.length + 1) * B := by
    rw [ht, mul_assoc, Nat.succ_mul xs.length B]
    unfold B
    omega
  rw [two_batches _ _ B (List.length_pos_of_ne_nil hne) hlen (Nat.succ_pos _) hmin hmax]
  constructor
  · rintro ⟨ys, hys, hc, he⟩
    obtain ⟨zs, hz, rfl⟩ := List.sublist_map_iff.mp hys
    rw [List.length_map, hlen] at hc
    rw [hsum, ht, show zs.length = xs.length by omega, mul_assoc] at he
    obtain ⟨l, r, rfl, hl, hr⟩ := List.sublist_append_iff.mp hz
    obtain ⟨k, -, rfl⟩ := List.sublist_replicate_iff.mp hr
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero] at he
    exact ⟨l, hl, by omega⟩
  · rintro ⟨l, hl, he⟩
    let zs := l ++ List.replicate (xs.length - l.length) 0
    have hz : zs.Sublist (xs ++ List.replicate xs.length 0) :=
      hl.append ((List.replicate_sublist_replicate 0).2 (Nat.sub_le _ _))
    have hc : zs.length = xs.length := by simp [zs, Nat.add_sub_of_le hl.length_le]
    refine ⟨_, hz.map (fun a => B + a), by rw [List.length_map, hc, hlen], ?_⟩
    rw [hsum, hc, ht, mul_assoc]
    have hs : zs.sum = l.sum := by simp [zs]
    omega

/-! ### Adding the same binary offset to every entry -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

-- The first output frame of PARTITION → SUBSET-SUM is the sum, even for an empty list.
private def totalBits := firstFrame ∘ Partition.reduceToSubsetSum

private theorem totalBits_encode (xs : List ℕ) : totalBits (bitEncode xs) = encodeNat xs.sum := by
  simp only [totalBits, Function.comp_apply, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    encodeSS, firstFrame_delimit]

private theorem polyTotalBits : IsPolyTime totalBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

-- The pending frames contain the offset followed by all as-yet unprocessed entries.
-- A reserve of |pending|² bits shrinks with each entry and pays for copying the offset.
private def state (pending out : List Bool) : List Bool :=
  delimit pending ++ (delimit (List.replicate (pending.length ^ 2) false) ++ out)

private theorem polyState {p o : List Bool → List Bool} (hp : IsPolyTime p) (ho : IsPolyTime o) :
    IsPolyTime fun x => state (p x) (o x) := by
  have h := hp.comp (polySize (Polynomial.X ^ 2))
  simp only [Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X] at h
  exact polyPack hp (polyPack h ho)

private def advance (s : List Bool) : List Bool :=
  let p := firstFrame s
  let offset := delimit (firstFrame p)
  let rest := afterFrame p
  let newJob := totalBits (offset ++ delimit (firstFrame rest))
  state (offset ++ afterFrame rest) (afterFrame (afterFrame s) ++ delimit newJob)

-- This guard enforces the size condition of `IsPolyTime.iterate` even on malformed states.
private def step (s : List Bool) : List Bool :=
  if (advance s).length ≤ s.length then advance s else s

private theorem polyStep : IsPolyTime step := by
  have hB := polyFirstFrame.comp polyFirstFrame
  have hr := polyFirstFrame.comp polyAfterFrame
  have hpair := polyPack hB ((hr.comp polyFirstFrame).comp polyDelimit)
  have hjob := (hpair.comp polyTotalBits).comp polyDelimit
  have ha : IsPolyTime advance := polyState (polyPack hB (hr.comp polyAfterFrame))
    (polyAppend (polyAfterFrame.comp polyAfterFrame) hjob)
  have htest := (polyPair isPolyTime_id ha).comp polyLengthLe
  simp only [Function.comp_def, id_eq] at htest
  unfold step
  simpa only [decide_eq_true_eq, id_eq] using polyIte htest ha isPolyTime_id

private theorem step_cons (B a : ℕ) (xs : List ℕ) (out : List Bool) :
    step (state (bitEncode (B :: a :: xs)) out) =
      state (bitEncode (B :: xs)) (out ++ delimit (encodeNat (B + a))) := by
  have hsum := totalBits_encode [B, a]
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  change totalBits (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ [])) = _ at hsum
  rw [List.append_nil] at hsum
  have he : advance (state (bitEncode (B :: a :: xs)) out) =
      state (bitEncode (B :: xs)) (out ++ delimit (encodeNat (B + a))) := by
    change advance (state (delimit (encodeNat B) ++
      (delimit (encodeNat a) ++ bitEncode xs)) out) = _
    simp only [advance, state, firstFrame_delimit, afterFrame_delimit, hsum]
    rfl
  have hsize := Partition.sum_encoding_length_le [B, a]
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsize
  have hlt : (bitEncode (B :: xs)).length < (bitEncode (B :: a :: xs)).length := by
    change (delimit (encodeNat B) ++ bitEncode xs).length <
      (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ bitEncode xs)).length
    simp only [List.length_append, length_delimit]
    omega
  have hle : (bitEncode [B, a]).length ≤ (bitEncode (B :: a :: xs)).length := by
    change (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ [])).length ≤
      (delimit (encodeNat B) ++ (delimit (encodeNat a) ++ bitEncode xs)).length
    simp
  rw [step, he, ite_eq_left]
  simp only [state, List.length_append, length_delimit, List.length_replicate]
  nlinarith [hsize.trans hle]

-- With only the offset left, a proposed extra frame would increase the state's length.
private theorem step_stop (b out : List Bool) :
    step (state (delimit b ++ []) out) = state (delimit b ++ []) out := by
  unfold step
  apply ite_eq_right
  simp only [advance, state, firstFrame_delimit, afterFrame_delimit, afterFrame_nil,
    List.length_append, length_delimit, List.length_replicate]
  omega

private theorem run_offset (B : ℕ) (xs : List ℕ) (out : List Bool) (k : ℕ) (hk : xs.length ≤ k) :
    afterFrame (afterFrame (step^[k] (state (bitEncode (B :: xs)) out))) =
      out ++ bitEncode (xs.map (B + ·)) := by
  induction xs generalizing k out with
  | nil =>
    rw [show bitEncode [B] = delimit (encodeNat B) ++ [] from rfl,
      Function.iterate_fixed (step_stop _ _)]
    simp only [state, afterFrame_delimit]
    exact (List.append_nil out).symm
  | cons a xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, step_cons, ih _ k (by simpa using hk), List.append_assoc]
      rfl

private def offsetAll (p : List Bool) : List Bool :=
  let s := state p []
  afterFrame (afterFrame (step^[(bitEncode s).length + 1] s))

private theorem polyOffsetAll : IsPolyTime offsetAll := by
  have hi := IsPolyTime.iterate polyStep 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> omega
  exact ((polyState isPolyTime_id (polyConst [])).comp hi).comp (polyAfterFrame.comp polyAfterFrame)

private theorem offsetAll_encode (B : ℕ) (xs : List ℕ) :
    offsetAll (bitEncode (B :: xs)) = bitEncode (xs.map (B + ·)) := by
  apply run_offset B xs []
  have h := length_le_length_flatten_delimit ((B :: xs).map encodeNat)
  rw [List.length_map, List.length_cons] at h
  change xs.length + 1 ≤ (bitEncode (B :: xs)).length at h
  simp only [length_bitEncode_bits, state, List.length_append, length_delimit]
  omega

/-! ### The reduction on all bit strings -/

-- A zero is an empty frame. Count the input frames for the padding, and prefix the
-- resulting list with the offset computed by summing a one and the original entries.
private def prepare (x : List Bool) : List Bool :=
  delimit (totalBits (delimit (encodeNat 1) ++ x)) ++
    (x ++ List.replicate (frameMarks x).length false)

private theorem polyPrepare : IsPolyTime prepare := by
  have hz := (show IsPolyTime frameMarks from polyScan _ _ _).comp (polySize Polynomial.X)
  simp only [Function.comp_def, Polynomial.eval_X] at hz
  exact polyPack ((polyPack (polyConst (encodeNat 1)) isPolyTime_id).comp polyTotalBits)
    (polyAppend isPolyTime_id hz)

private theorem prepare_encode (xs : List ℕ) :
    prepare (bitEncode xs) = bitEncode ((xs.sum + 1) :: (xs ++ List.replicate xs.length 0)) := by
  have hs := totalBits_encode (1 :: xs)
  rw [List.sum_cons, add_comm] at hs
  have hc : (frameMarks (bitEncode xs)).length = xs.length := by
    change (frameMarks ((xs.map encodeNat).map delimit).flatten).length = xs.length
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  change delimit (totalBits (bitEncode (1 :: xs))) ++ _ = _
  rw [hs, hc]
  change _ = delimit (encodeNat (xs.sum + 1)) ++
    (((xs ++ List.replicate xs.length 0).map encodeNat).map delimit).flatten
  rw [List.map_append, List.map_append, List.flatten_append, List.map_replicate,
    List.map_replicate, show delimit (encodeNat 0) = [false] from rfl,
    List.flatten_replicate_singleton]
  rfl

-- Sum a list of threes to get the bound. Dropping the low bit of the total job size
-- gives the capacity, including when that total is odd.
private def scheduleBits (x : List Bool) : List Bool :=
  let w := offsetAll (prepare x)
  delimit (totalBits w).tail ++ (delimit w ++ totalBits (marks (delimit (encodeNat 3)) x))

private theorem polyScheduleBits : IsPolyTime scheduleBits := by
  have hw := polyPrepare.comp polyOffsetAll
  have hk : IsPolyTime (marks (delimit (encodeNat 3))) := polyBlocks _ _ _
  have h := polyPack ((hw.comp polyTotalBits).comp polyTail) (polyPack hw (hk.comp polyTotalBits))
  unfold scheduleBits
  simpa only [Function.comp_def] using h

private theorem scheduleBits_encode (xs : List ℕ) :
    scheduleBits (bitEncode xs) = bitEncode ((jobs xs).sum / 2, jobs xs, 3 * xs.length) := by
  have hk : marks (delimit (encodeNat 3)) (bitEncode xs) =
      bitEncode (List.replicate xs.length (3 : ℕ)) := by
    change marks _ ((xs.map encodeNat).map delimit).flatten =
      (((List.replicate xs.length (3 : ℕ)).map encodeNat).map delimit).flatten
    rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]
  simp only [scheduleBits, prepare_encode, offsetAll_encode, hk, totalBits_encode,
    SSVerify.tail_encodeNat, List.sum_replicate, smul_eq_mul, mul_comm xs.length 3]
  rfl

-- The Karp map always produces a canonical, nonempty PARTITION instance. In particular
-- it sends bad SUBSET-SUM strings to `[1]`, whose odd sum prevents two full batches.
private theorem from_subsetSum (x : List Bool) :
    subsetSumDec x = unitParallelTaskCompletionTimeDec
      (scheduleBits (Partition.reduceFromSubsetSum x)) := by
  obtain ⟨xs, hne, he⟩ :
      ∃ xs : List ℕ, xs ≠ [] ∧ Partition.reduceFromSubsetSum x = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    cases SSVerify.decodeSS x with
    | none => exact ⟨[1], by simp, rfl⟩
    | some p => exact ⟨Partition.fromSubsetSum p.1 p.2, by simp [Partition.fromSubsetSum], rfl⟩
  rw [Partition.reduceFromSubsetSum_correct, he, scheduleBits_encode, Bool.eq_iff_iff,
    Partition.partitionDec_bitEncode, unitParallelTaskCompletionTimeDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, jobs_correct xs hne]

/-- **SAT reduces to UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound
(`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Drozdowski and Dell'Olmo (2000). -/
public theorem satDec_polyManyOneRed_unitParallelTaskCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitParallelTaskCompletionTimeDec :=
  (subsetSumDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨scheduleBits ∘ Partition.reduceFromSubsetSum,
      Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp polyScheduleBits,
      from_subsetSum⟩

end MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

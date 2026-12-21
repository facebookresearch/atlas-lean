/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to COUPLED-TASK SCHEDULING

We reduce via binary PARTITION. For total weight `T`, make a barrier job with two unit
operations and an exact delay of `2T + 1`. With deadline `4T + 3`, this leaves `2T + 1` slots
in the gap and `2T` outside, regardless of when the barrier starts. We discard zero weights and
turn each positive weight `a` into a contiguous job of length `4a`. Both groups of jobs occupy
an even number of slots, so neither group can use more than `2T`. As their lengths total `4T`,
each group has half the weight. Conversely, given a partition, we start the barrier at zero and
schedule each half consecutively, one in the gap and one after it.

The constants allow us to compute the gap and the deadline by prefixing low bits to the sum
from `Partition.reduceToSubsetSum`. That same map supplies canonical doubled weights, which a
finite-state scan turns into jobs. The construction and proof here are independent of the
underlying hardness reference in the statement.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Partition (PartitionFeasible)

private def item (a : ℕ) : ℕ × ℕ × ℕ := (4 * a - 1, 0, 1)

private def barrier (T : ℕ) : ℕ × ℕ × ℕ := (1, 2 * T + 1, 1)

private def schedule (xs : List ℕ) : CoupledTaskSchedulingInstance :=
  (barrier xs.sum :: xs.map item, 4 * xs.sum + 3)

/-! ### Reading a schedule as a packing of contiguous intervals -/

-- The barrier starts at `b`. Each item is wholly before, between or after its operations.
private def Fits {n : ℕ} (w : Fin n → ℕ) (T : ℕ) : Prop :=
  ∃ (b : ℕ) (s : Fin n → ℕ), b + 2 * T + 3 ≤ 4 * T + 3 ∧
    (∀ i, s i + 4 * w i ≤ 4 * T + 3) ∧
    (∀ i, s i + 4 * w i ≤ b ∨
      (b + 1 ≤ s i ∧ s i + 4 * w i ≤ b + 2 * T + 2) ∨ b + 2 * T + 3 ≤ s i) ∧
    ∀ i j, i ≠ j → s i + 4 * w i ≤ s j ∨ s j + 4 * w j ≤ s i

private def Apart (a c : ℕ × ℕ × ℕ) (s t : ℕ) : Prop :=
  ∀ I ∈ operations a s, ∀ J ∈ operations c t, I.2 ≤ J.1 ∨ J.2 ≤ I.1

private theorem apart_barrier (T b s a : ℕ) (ha : 0 < a) :
    Apart (barrier T) (item a) b s ↔ s + 4 * a ≤ b ∨
      (b + 1 ≤ s ∧ s + 4 * a ≤ b + 2 * T + 2) ∨ b + 2 * T + 3 ≤ s := by
  simp [Apart, operations, item, barrier]
  omega

private theorem apart_items (s t a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    Apart (item a) (item c) s t ↔ s + 4 * a ≤ t ∨ t + 4 * c ≤ s := by
  simp [Apart, operations, item]
  omega

private theorem feasible_iff_fits {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (T : ℕ)
    (jobs : List (ℕ × ℕ × ℕ)) (hj : jobs = List.ofFn fun i => item (w i)) :
    CoupledTaskSchedulingFeasible (barrier T :: jobs, 4 * T + 3) ↔ Fits w T := by
  have hn : jobs.length = n := by rw [hj, List.length_ofFn]
  subst n
  have hg : jobs.get = fun i => item (w i) := List.ofFn_injective (by rwa [List.ofFn_get])
  have h0 : (barrier T :: jobs).get 0 = barrier T := rfl
  have hs (i : Fin jobs.length) : (barrier T :: jobs).get i.succ = item (w i) :=
    congrFun hg i
  change (∃ s : Fin (jobs.length + 1) → ℕ,
    (∀ j, s j + ((barrier T :: jobs).get j).1 + ((barrier T :: jobs).get j).2.1 +
      ((barrier T :: jobs).get j).2.2 ≤ 4 * T + 3) ∧
    ∀ j k : Fin (jobs.length + 1), j ≠ k →
      Apart ((barrier T :: jobs).get j) ((barrier T :: jobs).get k) (s j) (s k)) ↔ _
  rw [Fin.exists_fin_succ_pi, Fits]
  refine exists_congr fun b => exists_congr fun s => ?_
  have hrev (i : Fin jobs.length) : Apart (item (w i)) (barrier T) (s i) b ↔
      Apart (barrier T) (item (w i)) b (s i) :=
    ⟨fun h I hi J hj => (h J hj I hi).symm, fun h I hi J hj => (h J hj I hi).symm⟩
  have hb : b + (barrier T).1 + (barrier T).2.1 + (barrier T).2.2 = b + 2 * T + 3 := by
    simp [barrier]; omega
  have hi (i : Fin jobs.length) :
      s i + (item (w i)).1 + (item (w i)).2.1 + (item (w i)).2.2 = s i + 4 * w i := by
    have := hw i
    simp [item]; omega
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, h0, hs, hb, hi, hrev,
    apart_barrier T b _ _ (hw _), apart_items _ _ _ _ (hw _) (hw _)]
  simp [forall_and, and_assoc, Ne.symm (Fin.succ_ne_zero _)]

/-! ### Recovering a partition from a schedule -/

private theorem split_of_fits {n : ℕ} (w : Fin n → ℕ) (T : ℕ) (ht : ∑ i, w i = T)
    (h : Fits w T) : ∃ A : Finset (Fin n), (∑ i ∈ A, w i) * 2 = T := by
  obtain ⟨b, s, hb, hd, hp, hs⟩ := h
  let slots i := Ico (s i) (s i + 4 * w i)
  have size (B : Finset (Fin n)) : #(B.biUnion slots) = 4 * ∑ i ∈ B, w i := by
    have disj : (B : Set (Fin n)).PairwiseDisjoint slots := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro t hti htj
      have hi := mem_Ico.mp hti
      have hj := mem_Ico.mp htj
      rcases hs i j hij with h | h <;> omega
    rw [card_biUnion disj, mul_sum]
    simp [slots]
  let A := univ.filter fun i => b + 1 ≤ s i ∧ s i + 4 * w i ≤ b + 2 * T + 2
  have inside : A.biUnion slots ⊆ Ico (b + 1) (b + 2 * T + 2) := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := mem_biUnion.mp ht
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hi).2
    exact Ico_subset_Ico h₁ h₂ hit
  have outside : Aᶜ.biUnion slots ⊆ Ico 0 b ∪ Ico (b + 2 * T + 3) (4 * T + 3) := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := mem_biUnion.mp ht
    rcases hp i with h | h | h
    · exact mem_union_left _ (Ico_subset_Ico (Nat.zero_le _) h hit)
    · exact (mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)).elim
    · exact mem_union_right _ (Ico_subset_Ico h (hd i) hit)
  have h₁ := card_le_card inside
  have h₂ := (card_le_card outside).trans (card_union_le _ _)
  rw [size, Nat.card_Ico] at h₁
  rw [size, Nat.card_Ico, Nat.card_Ico] at h₂
  have he := (sum_add_sum_compl A w).trans ht
  exact ⟨A, by omega⟩

/-! ### Packing each half in index order -/

private theorem fits_of_split {n : ℕ} (w : Fin n → ℕ) (T : ℕ) (ht : ∑ i, w i = T)
    (A : Finset (Fin n)) (ha : (∑ i ∈ A, w i) * 2 = T) : Fits w T := by
  have hc : (∑ i ∈ Aᶜ, w i) * 2 = T := by
    have := (sum_add_sum_compl A w).trans ht
    omega
  let offset (B : Finset (Fin n)) (i : Fin n) := 4 * ∑ j ∈ B with j < i, w j
  have pack (B : Finset (Fin n)) (i : Fin n) (hi : i ∈ B) :
      offset B i + 4 * w i ≤ 4 * ∑ j ∈ B, w j ∧
      ∀ j, i < j → offset B i + 4 * w i ≤ offset B j := by
    have extend (C : Finset (Fin n)) (h : insert i (B.filter (· < i)) ⊆ C) :
        offset B i + 4 * w i ≤ 4 * ∑ j ∈ C, w j := by
      have he := sum_le_sum_of_subset (f := w) h
      rw [sum_insert (by simp)] at he
      unfold offset
      omega
    refine ⟨extend B (insert_subset hi (filter_subset _ _)), fun j hij => extend _ ?_⟩
    exact insert_subset (mem_filter.mpr ⟨hi, hij⟩)
      (monotone_filter_right B fun _ _ hk => lt_trans hk hij)
  let s i := if i ∈ A then 1 + offset A i else 2 * T + 3 + offset Aᶜ i
  have bounds (i : Fin n) : (i ∈ A → 1 ≤ s i ∧ s i + 4 * w i ≤ 2 * T + 1) ∧
      (i ∉ A → 2 * T + 3 ≤ s i ∧ s i + 4 * w i ≤ 4 * T + 3) := by
    constructor <;> intro hi
    · have := (pack A i hi).1
      simp only [s, hi, ↓reduceIte]
      omega
    · have := (pack Aᶜ i (mem_compl.mpr hi)).1
      simp only [s, hi, ↓reduceIte]
      omega
  refine ⟨0, s, by omega, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · have := (bounds i).1 hi
      omega
    · exact ((bounds i).2 hi).2
  · intro i
    by_cases hi : i ∈ A
    · have := (bounds i).1 hi
      omega
    · have := (bounds i).2 hi
      omega
  · intro i j hij
    have ordered (i j : Fin n) (h : i < j) : s i + 4 * w i ≤ s j ∨ s j + 4 * w j ≤ s i := by
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · left
        simpa [s, hi, hj, Nat.add_assoc] using (pack A i hi).2 j h
      · have := (bounds i).1 hi
        have := (bounds j).2 hj
        omega
      · have := (bounds i).2 hi
        have := (bounds j).1 hj
        omega
      · left
        simpa [s, hi, hj, Nat.add_assoc] using (pack Aᶜ i (mem_compl.mpr hi)).2 j h
    exact (lt_or_gt_of_ne hij).elim (ordered i j) fun h => (ordered j i h).symm

private theorem schedule_correct (xs : List ℕ) (hx : ∀ a ∈ xs, 0 < a) :
    CoupledTaskSchedulingFeasible (schedule xs) ↔ PartitionFeasible xs := by
  have ht : ∑ i, xs.get i = xs.sum := Fin.sum_univ_getElem xs
  have hj : xs.map item = List.ofFn (item ∘ xs.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  rw [schedule, feasible_iff_fits xs.get (fun i => hx _ (xs.get_mem i)) _ _ hj]
  have sub (z : ℕ) := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange xs.length)
    xs.get z
  simp only [← List.ofFn_eq_map, List.ofFn_get, List.mem_finRange, implies_true, true_and] at sub
  constructor
  · intro h
    obtain ⟨A, ha⟩ := split_of_fits xs.get xs.sum ht h
    obtain ⟨ys, hy, he⟩ := (sub _).mpr ⟨A, rfl⟩
    exact ⟨ys, hy, he ▸ ha⟩
  · rintro ⟨ys, hy, he⟩
    obtain ⟨A, ha⟩ := (sub ys.sum).mp ⟨ys, hy, rfl⟩
    exact fits_of_split xs.get xs.sum ht A (by rwa [ha])

/-! ### Turning canonical doubled weights into jobs -/

open PolynomialEncoding.StreamScan PolynomialEncoding.FrameMap
open Karp.Emit3 (encodeNat_bit0 encodeNat_bit1 encodeNat_eq_nil)

-- State 0 consumes the low zero of `2a` and writes the two low ones of `4a - 1`.
-- State 1 subtracts one from `a`, turning zeros into ones until it sees the first one.
-- State 2 writes the resulting zero only if another bit follows, so the representation
-- stays canonical even for powers of two. State 3 copies the remaining bits.
private def lengthStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, _ => (1, [true, true])
  | 1, false => (1, [true])
  | 1, true => (2, [])
  | 2, b => (3, [false, b])
  | _, b => (3, [b])

private theorem scan_pred (a : ℕ) :
    scan lengthStep (fun _ => []) 1 (encodeNat a) = encodeNat (a - 1) := by
  have copy (p : List Bool) : scan lengthStep (fun _ => []) 3 p = p := by
    induction p with
    | nil => rfl
    | cons b p ih => exact congrArg (b :: ·) ih
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      rw [encodeNat_bit0 _ hk, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, encodeNat_bit1]
      exact congrArg (true :: ·) (ih k (by omega))
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      rw [encodeNat_bit1, Nat.add_sub_cancel, encodeNat_bit0 _ hk]
      cases he : encodeNat k with
      | nil => exact (hk.ne' (encodeNat_eq_nil.mp he)).elim
      | cons b p => exact congrArg (false :: b :: ·) (copy p)

private theorem scan_length (a : ℕ) :
    scan lengthStep (fun _ => []) 0 (encodeNat (a * 2)) = encodeNat (4 * a - 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rfl
  rw [Nat.mul_comm a, encodeNat_bit0 _ ha,
    show 4 * a - 1 = 2 * (2 * (a - 1) + 1) + 1 by omega, encodeNat_bit1, encodeNat_bit1]
  exact congrArg (true :: true :: ·) (scan_pred a)

-- A bit of the first operation length is framed twice, as a field and as part of a job.
-- The closing chunk finishes that field, then writes the zero delay and unit second operation.
-- Empty payloads (zero weights) contribute nothing.
private def emitJobs := blocks [] (fun b => [true, true, true, b])
  (fun last => if last.isSome then delimit [false, false, true] else [])

private theorem encode_job (a L b : ℕ) : bitEncode (a, L, b) =
    delimit (encodeNat a) ++ (delimit (encodeNat L) ++ encodeNat b) := rfl

private theorem emitJobs_correct (xs : List ℕ) :
    emitJobs (xs.map (fun a => delimit (encodeNat (4 * a - 1)))).flatten =
      bitEncode ((xs.filter (· != 0)).map item) := by
  have frame (p : List Bool) :
      p.flatMap (fun b => [true, true, true, b]) ++ delimit [false, false, true] =
        delimit (delimit p ++ [false, true]) := by
    induction p with
    | nil => rfl
    | cons b p ih => exact congrArg (true :: true :: true :: b :: ·) ih
  induction xs with
  | nil =>
    simp only [emitJobs, List.map_nil, List.flatten_nil, blocks_nil]
    rfl
  | cons a xs ih =>
    unfold emitJobs at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, ih, List.nil_append]
    by_cases ha : a = 0
    · subst a
      rfl
    · have hp : encodeNat (4 * a - 1) ≠ [] := by rw [Ne, encodeNat_eq_nil]; omega
      have last : (encodeNat (4 * a - 1)).getLast?.isSome = true := by simp [hp]
      rw [last, ite_eq_left rfl, frame, List.filter_cons_of_pos (by simp [ha]), List.map_cons,
        DenseSAT.Converter.bitEncode_cons, item, encode_job]
      rfl

-- The SUBSET-SUM encoding has the sum in its first frame, followed by the doubled weights.
private def reframe (y : List Bool) : List Bool :=
  let total := field true false y
  let lengths := frameMap lengthStep (fun _ => []) 0 (field false true y)
  let head := delimit (delimit [true] ++ (delimit (true :: total) ++ [true]))
  delimit (head ++ emitJobs lengths) ++ (true :: true :: total)

private theorem reframe_correct (xs : List ℕ) :
    reframe (Karp.encodeSS (xs.map (· * 2)) xs.sum) =
      bitEncode (schedule (xs.filter (· != 0))) := by
  have weights : (xs.map (· * 2)).flatMap (fun a => delimit (encodeNat a)) =
      ((xs.map (fun a => encodeNat (a * 2))).map delimit).flatten := by
    simp [List.flatMap, Function.comp_def]
  have deadline : encodeNat (4 * xs.sum + 3) = true :: true :: encodeNat xs.sum := by
    rw [show 4 * xs.sum + 3 = 2 * (2 * xs.sum + 1) + 1 by omega, encodeNat_bit1,
      encodeNat_bit1]
  unfold reframe Karp.encodeSS schedule
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append, weights, frameMap_frames, List.sum_filter_bne_zero]
  simp only [List.map_map, Function.comp_def, scan_length, emitJobs_correct]
  rw [← deadline, ← encodeNat_bit1]
  change _ = delimit (bitEncode (barrier xs.sum :: (xs.filter (· != 0)).map item)) ++
    encodeNat (4 * xs.sum + 3)
  rw [DenseSAT.Converter.bitEncode_cons, barrier, encode_job]
  rfl

private def reduce (x : List Bool) : List Bool :=
  if (undelimitBlocks x).isSome then reframe (Partition.reduceToSubsetSum x) else []

private theorem poly_reduce : IsPolyTime reduce := by
  have ht := polyField true false
  have hh : IsPolyTime (fun y => delimit (delimit [true] ++
      (delimit (true :: field true false y) ++ [true]))) :=
    (polyAppend (KeyTheorems.PHCollapse.polyConst (delimit [true]))
      (polyAppend ((polyAppend (KeyTheorems.PHCollapse.polyConst [true]) ht).comp polyDelimit)
        (KeyTheorems.PHCollapse.polyConst [true]))).comp polyDelimit
  have hj := ((polyField false true).comp (polyFrameMap lengthStep (fun _ => []) 0)).comp
    (show IsPolyTime emitJobs from polyBlocks _ _ _)
  have hr : IsPolyTime reframe := polyAppend ((polyAppend hh hj).comp polyDelimit)
    (polyAppend (KeyTheorems.PHCollapse.polyConst [true, true]) ht)
  exact FrameLoop.polyIte polyUndelimitBlocksIsSome
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp hr)
    (KeyTheorems.PHCollapse.polyConst [])

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = coupledTaskSchedulingDec (reduce x) := by
  have guard : (undelimitBlocks x).isSome = (bitDecode (α := List ℕ) x).isSome := by
    simp [PolynomialEncoding.decode_list_nat]
  rw [reduce, guard, Partition.partitionDec]
  cases hd : bitDecode (α := List ℕ) x with
  | none => rfl
  | some xs =>
    have hx : ∀ a ∈ xs.filter (· != 0), 0 < a := by
      intro a ha
      exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp ha).2)
    have hw : WellFormed (schedule (xs.filter (· != 0))) := by
      intro t ht
      simp only [schedule, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨a, ha, rfl⟩
      · simp [barrier]
      · have := hx a ha
        simp [item]; omega
    classical
    change decide (PartitionFeasible xs) = _
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [Option.isSome_some, ↓reduceIte, Partition.reduceToSubsetSum, hd, reframe_correct,
      coupledTaskSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq,
      hw, true_and, schedule_correct _ hx, PartitionFeasible, List.sum_filter_bne_zero]
    constructor
    · rintro ⟨ys, hy, he⟩
      exact ⟨ys.filter (· != 0), hy.filter _, by rwa [List.sum_filter_bne_zero]⟩
    · rintro ⟨ys, hy, he⟩
      exact ⟨ys, hy.trans List.filter_sublist, he⟩

/-- **SAT reduces to COUPLED-TASK SCHEDULING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Orman and Potts (1997). -/
public theorem satDec_polyManyOneRed_coupledTaskScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coupledTaskSchedulingDec :=
  (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# From PARTITION to sequencing with two release times and two deadlines

For input sum `s`, a unit job forced to start at `2s` leaves two windows of size `2s`.
Each positive input `a` gives a job of length `4a`, free to use either window. This scaling
avoids rounding, and lets the bit-level map use only binary shifts after the existing
PARTITION-to-SUBSET-SUM computation. Zero entries contribute no jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open ReleaseDeadlinesScheduling Partition BitstringEncoding

-- `ds` contains the positive doubled weights from the SUBSET-SUM instance.
private def jobs (s : ℕ) (ds : List ℕ) : ReleaseDeadlinesSchedulingInstance :=
  (1, 2 * s, 2 * s + 1) :: ds.map fun d => (2 * d, 0, 2 * (2 * s) + 1)

private theorem jobs_wellFormed (s : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≠ 0) :
    WellFormed (jobs s ds) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    have := h d hd
    dsimp
    omega
  · refine (Finset.card_le_card (t := {2 * s, 0}) ?_).trans Finset.card_le_two
    intro r hr
    simp [jobs, Function.comp_def] at hr ⊢
    grind
  · refine (Finset.card_le_card (t := {2 * s + 1, 2 * (2 * s) + 1}) ?_).trans Finset.card_le_two
    intro d hd
    simp [jobs, Function.comp_def] at hd ⊢
    grind

private def Separated (ds ts : List ℕ) : Prop :=
  ∀ a < ds.length, ∀ b < ds.length, a < b →
    ts.getD a 0 + 2 * ds.getD a 0 ≤ ts.getD b 0 ∨
      ts.getD b 0 + 2 * ds.getD b 0 ≤ ts.getD a 0

private def InWindows (ds ts : List ℕ) (l m r D : ℕ) : Prop :=
  ∀ j < ds.length, (l ≤ ts.getD j 0 ∧ ts.getD j 0 + 2 * ds.getD j 0 ≤ m) ∨
    (r ≤ ts.getD j 0 ∧ ts.getD j 0 + 2 * ds.getD j 0 ≤ D)

-- Insert a job at the beginning of one of the two free intervals.
private theorem prepend_job {ds ts : List ℕ} {l m r D d t : ℕ} (hm : m ≤ r)
    (hs : Separated ds ts)
    (hw : (t = l ∧ l + 2 * d ≤ m ∧ InWindows ds ts (l + 2 * d) m r D) ∨
      (t = r ∧ r + 2 * d ≤ D ∧ InWindows ds ts l m (r + 2 * d) D)) :
    InWindows (d :: ds) (t :: ts) l m r D ∧ Separated (d :: ds) (t :: ts) := by
  constructor
  · rintro (_ | j) hj
    · simp only [List.getD_cons_zero]
      rcases hw with h | h <;> omega
    · simp only [List.getD_cons_succ]
      rcases hw with h | h <;> have := h.2.2 j (Nat.lt_of_succ_lt_succ hj) <;> omega
  · rintro (_ | a) ha (_ | b) hb hab
    · omega
    · simp only [List.getD_cons_zero, List.getD_cons_succ]
      rcases hw with h | h <;> have := h.2.2 b (Nat.lt_of_succ_lt_succ hb) <;> omega
    · omega
    · exact hs a (Nat.lt_of_succ_lt_succ ha) b (Nat.lt_of_succ_lt_succ hb)
        (Nat.lt_of_succ_lt_succ hab)

-- The sublist proof chooses a side for each occurrence, even when weights repeat.
private theorem pack {us ds : List ℕ} (hu : us.Sublist ds) (l m r D : ℕ) (hm : m ≤ r)
    (hl : l + 2 * us.sum ≤ m) (hr : r + 2 * ds.sum ≤ D + 2 * us.sum) :
    ∃ ts : List ℕ, ts.length = ds.length ∧ InWindows ds ts l m r D ∧ Separated ds ts := by
  induction hu generalizing l r with
  | slnil => exact ⟨[], rfl, by simp [InWindows], by simp [Separated]⟩
  | cons d h ih =>
    have := h.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [List.sum_cons] at hr
    obtain ⟨ts, ht, hw, hs⟩ := ih l (r + 2 * d) (by omega) hl (by omega)
    exact ⟨r :: ts, by simp [ht], prepend_job hm hs (.inr ⟨rfl, by omega, hw⟩)⟩
  | cons_cons d _ ih =>
    simp only [List.sum_cons] at hl hr
    obtain ⟨ts, ht, hw, hs⟩ := ih (l + 2 * d) r hm (by omega) (by omega)
    exact ⟨l :: ts, by simp [ht], prepend_job hm hs (.inl ⟨rfl, by omega, hw⟩)⟩

-- Remove the slots used by each job from the available sets. Unlike a sorted schedule,
-- this argument extracts a sublist in the original order, without permuting equal weights.
private theorem count_slots (ds ts : List ℕ) (A B : Finset ℕ) (hs : Separated ds ts)
    (hc : ∀ j < ds.length, let I := Finset.Ico (ts.getD j 0) (ts.getD j 0 + 2 * ds.getD j 0)
      I ⊆ A ∨ I ⊆ B) :
    ∃ us : List ℕ, us.Sublist ds ∧ 2 * us.sum ≤ A.card ∧ 2 * ds.sum ≤ B.card + 2 * us.sum := by
  induction ds generalizing ts A B with
  | nil => exact ⟨[], .slnil, by simp, by simp⟩
  | cons d ds ih =>
    let I := Finset.Ico (ts.getD 0 0) (ts.getD 0 0 + 2 * d)
    have hi : I ⊆ A ∨ I ⊆ B := hc 0 (by simp)
    have ht (j : ℕ) : ts.tail.getD j 0 = ts.getD (j + 1) 0 := by cases ts <;> rfl
    have hs' : Separated ds ts.tail := by
      intro a ha b hb hab
      rw [ht, ht]
      exact hs (a + 1) (Nat.succ_lt_succ ha) (b + 1) (Nat.succ_lt_succ hb)
        (Nat.succ_lt_succ hab)
    obtain ⟨us, hu, ha, hb⟩ := ih ts.tail (A \ I) (B \ I) hs' (by
      intro j hj
      have h := hs 0 (by simp) (j + 1) (Nat.succ_lt_succ hj) (by omega)
      have hsub := hc (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h hsub
      simp only [ht]
      rcases hsub with hsub | hsub
      · left
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨hsub hx, ?_⟩
        simp only [I, Finset.mem_Ico] at hx ⊢
        omega
      · right
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨hsub hx, ?_⟩
        simp only [I, Finset.mem_Ico] at hx ⊢
        omega)
    have hlen : I.card = 2 * d := by simp [I]
    rw [List.sum_cons]
    rcases hi with hi | hi
    · have := Finset.card_sdiff_add_card_eq_card hi
      have hB := Finset.card_le_card (Finset.sdiff_subset (s := B) (t := I))
      exact ⟨d :: us, hu.cons_cons d, by rw [List.sum_cons]; omega, by rw [List.sum_cons]; omega⟩
    · have := Finset.card_sdiff_add_card_eq_card hi
      exact ⟨us, hu.cons d, ha.trans (Finset.card_le_card Finset.sdiff_subset), by omega⟩

private theorem jobs_feasible (s : ℕ) (ds : List ℕ) (htotal : ds.sum = s * 2) :
    ReleaseDeadlinesSchedulingFeasible (jobs s ds) ↔ ∃ us : List ℕ, us.Sublist ds ∧ us.sum = s := by
  have hlen : (jobs s ds).length = ds.length + 1 := by simp [jobs]
  have hj (j : ℕ) (h : j < ds.length) :
      (jobs s ds).getD (j + 1) (0, 0, 0) = (2 * ds.getD j 0, 0, 2 * (2 * s) + 1) := by
    rw [jobs, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa), List.getElem_map,
      List.getD_eq_getElem _ _ h]
  constructor
  · rintro ⟨ts, _, hw, hs⟩
    have h0 := hw 0 (by rw [hlen]; omega)
    change 2 * s ≤ ts.getD 0 0 ∧ ts.getD 0 0 + 1 ≤ 2 * s + 1 at h0
    have ht (j : ℕ) : ts.tail.getD j 0 = ts.getD (j + 1) 0 := by cases ts <;> rfl
    obtain ⟨us, hu, ha, hb⟩ := count_slots ds ts.tail (Finset.Ico 0 (2 * s))
        (Finset.Ico (2 * s + 1) (2 * (2 * s) + 1)) (by
      intro a ha b hb hab
      have h := hs (a + 1) (by omega) (b + 1) (by omega) (by omega)
      rw [hj a ha, hj b hb] at h
      rw [ht, ht]
      exact h) (by
      intro j h
      have hd := hw (j + 1) (by omega)
      have hp := hs 0 (by omega) (j + 1) (by omega) (by omega)
      rw [hj j h] at hd hp
      simp only [jobs, List.getD_cons_zero] at hp
      simp only [ht]
      rcases hp with hp | hp
      · exact .inr (Finset.Ico_subset_Ico (by omega) hd.2)
      · exact .inl (Finset.Ico_subset_Ico (Nat.zero_le _) (by omega)))
    rw [Nat.card_Ico] at ha hb
    exact ⟨us, hu, by omega⟩
  · rintro ⟨us, hu, he⟩
    obtain ⟨ts, ht, hw, hs⟩ := pack hu 0 (2 * s) (2 * s + 1) (2 * (2 * s) + 1)
      (by omega) (by omega) (by omega)
    refine ⟨2 * s :: ts, by simp [hlen, ht], ?_, ?_⟩
    · rintro (_ | j) h
      · exact ⟨le_rfl, le_rfl⟩
      · have hj' : j < ds.length := by omega
        rw [hj j hj', List.getD_cons_succ]
        have := hw j hj'
        exact ⟨Nat.zero_le _, by dsimp; omega⟩
    · rintro a ha (_ | b) hb hab
      · omega
      have hb' : b < ds.length := by omega
      rw [hj b hb', List.getD_cons_succ]
      cases a with
      | zero =>
        have := hw b hb'
        simp only [jobs, List.getD_cons_zero]
        omega
      | succ a =>
        rw [hj a (by omega), List.getD_cons_succ]
        exact hs a (by omega) b hb' (by omega)

/-! ### Emitting a copy of the common deadline in every job -/

open ComplexityTheory Computability
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit0 encodeNat_bit1 encodeNat_eq_nil)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding (decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private def twice (c : Bits) : Bits := if c.isEmpty then [] else [false] ++ c

private theorem twice_encode (s : ℕ) : twice (encodeNat s) = encodeNat (2 * s) := by
  by_cases h : s = 0
  · subst s; rfl
  · simp [twice, List.isEmpty_iff, encodeNat_eq_nil, h, encodeNat_bit0 s (by omega)]

private theorem polyTwice {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => twice (f x) :=
  polyIte (hf.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) hf)

private def separator (c : Bits) : Bits :=
  delimit (delimit [true] ++ (delimit (twice c) ++ ([true] ++ c)))

private def emitJob (c p : Bits) : Bits :=
  if p.isEmpty then []
  else delimit (delimit ([false] ++ p) ++ (delimit [] ++ ([true] ++ twice c)))

-- The current sum field, unread weight frames, and output prefix are followed by padding.
-- Its quadratic decrease pays for duplicating the sum field each time a frame is consumed.
private def paddedState (c xs out : Bits) : Bits :=
  delimit c ++ (delimit xs ++ (delimit out ++
    List.replicate (32 * (c ++ xs).length ^ 2) false))

private theorem polyState {c xs out : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs)
    (ho : IsPolyTime out) : IsPolyTime fun x => paddedState (c x) (xs x) (out x) := by
  have hp : IsPolyTime (fun a : Bits => List.replicate (32 * a.length ^ 2) false) := by
    convert polySize (Polynomial.C 32 * Polynomial.X ^ 2) using 2 with a
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact polyPack hc (polyPack hx (polyPack ho ((polyAppend hc hx).comp hp)))

private def output (z : Bits) : Bits := firstFrame (afterFrame (afterFrame z))

private def advance (z : Bits) : Bits :=
  let c := firstFrame z
  let xs := firstFrame (afterFrame z)
  paddedState c (afterFrame xs) (output z ++ emitJob c (firstFrame xs))

-- The guard enforces the iteration bound even on strings that do not encode padded states.
private def step (z : Bits) : Bits :=
  if (advance z).length ≤ z.length then advance z else []

private theorem polyStep : IsPolyTime step := by
  have hc := polyFirstFrame
  have hx := polyAfterFrame.comp hc
  have hp := hx.comp hc
  have ho := (polyAfterFrame.comp polyAfterFrame).comp hc
  have he : IsPolyTime fun z => emitJob (firstFrame z) (firstFrame (firstFrame (afterFrame z))) :=
    polyIte (hp.comp polyIsEmpty) (polyConst [])
      ((polyPack (polyAppend (polyConst [false]) hp)
        (polyPack (polyConst []) (polyAppend (polyConst [true]) (polyTwice hc)))).comp polyDelimit)
  have ha : IsPolyTime advance := polyState hc (hx.comp polyAfterFrame) (polyAppend ho he)
  have hid : IsPolyTime (fun z : Bits => z) := polyDecode polyEncode
  unfold step
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte ((polyPair hid ha).comp polyLengthLe) ha (polyConst [])

private theorem step_frame (c p xs out : Bits) :
    step (paddedState c (delimit p ++ xs) out) =
      paddedState c xs (out ++ emitJob c p) := by
  have ha : advance (paddedState c (delimit p ++ xs) out) =
      paddedState c xs (out ++ emitJob c p) := by
    simp only [advance, output, paddedState, firstFrame_delimit, afterFrame_delimit]
  rw [step, ha]
  suffices h : (paddedState c xs (out ++ emitJob c p)).length ≤
      (paddedState c (delimit p ++ xs) out).length by simp [h]
  have ht : (twice c).length ≤ c.length + 1 := by
    unfold twice
    split <;> simp
  have he : (emitJob c p).length ≤ 4 * p.length + 2 * c.length + 13 := by
    unfold emitJob
    split
    · simp
    · simp only [length_delimit, List.length_append, List.length_cons, List.length_nil]
      omega
  simp only [paddedState, List.length_append, length_delimit, List.length_replicate]
  nlinarith

private theorem step_done (c out : Bits) : step (paddedState c [] out) = paddedState c [] out := by
  have ha : advance (paddedState c [] out) = paddedState c [] out := by
    simp only [advance, output, paddedState, firstFrame_delimit, afterFrame_delimit,
      firstFrame_nil, afterFrame_nil, emitJob, List.isEmpty_nil, ↓reduceIte, List.append_nil]
  simp [step, ha]

private theorem run_frames (s : ℕ) (ds : List ℕ) (k : ℕ) (out : Bits) (hk : ds.length ≤ k) :
    output (step^[k] (paddedState (encodeNat s) (bitEncode ds) out)) =
      out ++ bitEncode ((ds.filter (· != 0)).map fun d => (2 * d, 0, 2 * (2 * s) + 1)) := by
  induction ds generalizing k out with
  | nil =>
    change output (step^[k] (paddedState (encodeNat s) [] out)) = out ++ []
    rw [Function.iterate_fixed (step_done _ _), List.append_nil]
    simp only [output, paddedState, firstFrame_delimit, afterFrame_delimit]
  | cons d ds ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, bitEncode_cons, step_frame, ih _ _ (by simpa using hk),
        List.append_assoc]
      by_cases hd : d = 0
      · subst d
        rw [show emitJob (encodeNat s) (bitEncode (0 : ℕ)) = [] from rfl]
        simp
      · rw [List.filter_cons_of_pos (p := fun x : ℕ => x != 0) (bne_iff_ne.mpr hd),
          List.map_cons, bitEncode_cons]
        have he : emitJob (encodeNat s) (bitEncode d) =
            delimit (bitEncode (2 * d, 0, 2 * (2 * s) + 1)) := by
          change emitJob (encodeNat s) (encodeNat d) =
            delimit (delimit (encodeNat (2 * d)) ++ (delimit [] ++ encodeNat (2 * (2 * s) + 1)))
          simp [emitJob, List.isEmpty_iff, encodeNat_eq_nil, hd, twice_encode,
            encodeNat_bit0 d (by omega), encodeNat_bit1]
        rw [he]

private def initial (y : Bits) : Bits :=
  paddedState (firstFrame y) (afterFrame y) (separator (firstFrame y))

private def reframe (y : Bits) : Bits :=
  output (step^[(bitEncode (initial y)).length + 1] (initial y))

private theorem polyReframe : IsPolyTime reframe := by
  have hf := polyFirstFrame
  have hi : IsPolyTime initial := polyState hf polyAfterFrame
    ((polyPack (polyConst [true])
      (polyPack (polyTwice hf) (polyAppend (polyConst [true]) hf))).comp polyDelimit)
  have hloop := IsPolyTime.iterate polyStep 0 (by
    intro z
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> simp_all)
  exact (hi.comp hloop).comp ((polyAfterFrame.comp polyAfterFrame).comp hf)

private theorem reframe_encodeSS (ds : List ℕ) (s : ℕ) :
    reframe (encodeSS ds s) = bitEncode (jobs s (ds.filter (· != 0))) := by
  have hi : initial (encodeSS ds s) =
      paddedState (encodeNat s) (bitEncode ds) (separator (encodeNat s)) := by
    rw [initial, encodeSS, firstFrame_delimit, afterFrame_delimit, bitEncode_eq_flatMap]
    rfl
  have hs : separator (encodeNat s) = delimit (bitEncode ((1, 2 * s, 2 * s + 1) : ℕ × ℕ × ℕ)) := by
    have henc (a b c : ℕ) : bitEncode (a, b, c) =
        delimit (encodeNat a) ++ (delimit (encodeNat b) ++ encodeNat c) := rfl
    rw [henc, separator, twice_encode, encodeNat_bit1, show encodeNat 1 = [true] by decide]
    rfl
  rw [reframe, hi, run_frames, hs, jobs, bitEncode_cons]
  have := decoded_list_length_le (bitDecode_bitEncode ds)
  rw [length_bitEncode_bits]
  simp only [paddedState, List.length_append, length_delimit]
  omega

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then reframe (reduceToSubsetSum x) else [true]

private theorem polyReduce : IsPolyTime reduce := by
  have hid : IsPolyTime (fun z : Bits => z) := polyDecode polyEncode
  exact polyIte (polyDecodable_list polyDecodable_nat _ hid)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyReframe) (polyConst [true])

/-- **PARTITION reduces to SEQUENCING WITH RELEASE TIMES AND DEADLINES with two release times and
two deadlines.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS1], comment, and Theorem 3.8.
-/
public theorem partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      sequencingWithReleaseTimesAndDeadlinesTwoValuesDec := by
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hbad : bitDecode (α := ReleaseDeadlinesSchedulingInstance) [true] = none := rfl
    simp [partitionDec, reduce, hx, sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, hbad]
  | some as =>
    let ds := (as.map (· * 2)).filter (· != 0)
    have htotal : ds.sum = as.sum * 2 := by
      unfold ds
      rw [List.sum_filter_bne_zero]
      simpa using List.sum_map_mul_right as id 2
    have hw := jobs_wellFormed as.sum ds (by
      intro d hd
      exact bne_iff_ne.mp (List.mem_filter.mp hd).2)
    have hr : reduce x = bitEncode (jobs as.sum ds) := by
      simp [reduce, hx, reduceToSubsetSum, reframe_encodeSS, ds]
    apply Bool.eq_iff_iff.mpr
    simp only [partitionDec, hx, hr, sequencingWithReleaseTimesAndDeadlinesTwoValuesDec,
      bitDecode_bitEncode, decide_eq_true_eq, hw, true_and, jobs_feasible _ _ htotal,
      feasible_iff_doubled_sublist]
    constructor
    · rintro ⟨us, hu, he⟩
      exact ⟨us.filter (· != 0), hu.filter _, by rw [List.sum_filter_bne_zero, he]⟩
    · rintro ⟨us, hu, he⟩
      exact ⟨us, hu.trans List.filter_sublist, he⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

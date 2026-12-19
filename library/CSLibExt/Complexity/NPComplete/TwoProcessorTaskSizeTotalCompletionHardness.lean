/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Hardness of two-processor scheduling with task sizes and total completion time

We reduce binary PARTITION. Suppose the jobs built so far have total work `2h` and minimum
sum of completion times `c`. For each new entry `a`, put `p = c + 2h + 1` and add two
single-processor jobs of lengths `p + 2a` and `p`. Set the new cost bound to `c` plus the
new total work. Subtracting the two new processing times leaves just `c + 2h` for their
starts and all earlier completion times. Thus every earlier job finishes before either new
job finishes. The two starts must sum to at least `2h` to accommodate the earlier work, and
attaining the bound forces equality.

Consequently, each pair extends the two occupied time intervals by `p` each, plus `2a` on
one side. A final job using both processors forces the two intervals to have equal length.
We prove this using occupancy counts, without assuming a schedule names the processors.

The reduction is derived here. Each numeric register needs at most five bits per input bit,
so a quadratic workspace suffices for all the jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

open Partition

private structure Batch where
  jobs : List (ℕ × ℕ)
  half : ℕ
  cost : ℕ

private def span (b : Batch) := b.cost + 2 * b.half + 1

private def extendBatch (a : ℕ) (b : Batch) : Batch :=
  let h := b.half + span b + a
  ⟨(span b + 2 * a, 1) :: (span b, 1) :: b.jobs, h, b.cost + 2 * h⟩

private def batch : List ℕ → Batch
  | [] => ⟨[], 0, 0⟩
  | a :: xs => extendBatch a (batch xs)

private def finish (b : Batch) : TwoProcessorTaskSizeTotalCompletionInstance :=
  ((span b, 2) :: b.jobs, span b + b.half + b.cost)

/-! ### Accounting for a schedule one job at a time -/

private def busy (s p k t : ℕ) := if s ≤ t ∧ t < s + p then k else 0

private def slot (u t : ℕ) := if t < u then 1 else 0

-- A schedule with total completion time C and occupancy f, exposing the list recursion.
private inductive Trace : List (ℕ × ℕ) → ℕ → (ℕ → ℕ) → Prop
  | nil : Trace [] 0 (fun _ => 0)
  | cons {js C f} (s p k : ℕ) (rest : Trace js C f) :
      Trace ((p, k) :: js) (s + p + C) (fun t => busy s p k t + f t)

private theorem trace_iff (js : List (ℕ × ℕ)) (C : ℕ) (f : ℕ → ℕ) :
    Trace js C f ↔ ∃ s : Fin js.length → ℕ,
      C = ∑ j, (s j + (js.get j).1) ∧
      f = fun t => ∑ j, busy (s j) (js.get j).1 (js.get j).2 t := by
  induction js generalizing C f with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨fun _ => 0, by simp, by simp⟩
    · rintro ⟨s, rfl, rfl⟩; simpa using Trace.nil
  | cons j js ih =>
    obtain ⟨p, k⟩ := j
    constructor
    · intro h
      cases h with
      | cons s _ _ h =>
        obtain ⟨r, rfl, rfl⟩ := (ih _ _).mp h
        refine ⟨Fin.cons s r, ?_, ?_⟩ <;> simp [Fin.sum_univ_succ]
    · rintro ⟨s, rfl, rfl⟩
      have h := (ih _ _).mpr ⟨fun i => s i.succ, rfl, rfl⟩
      simpa [Fin.sum_univ_succ] using Trace.cons (s 0) p k h

private theorem feasible_iff (js : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorTaskSizeTotalCompletionFeasible (js, K) ↔
      ∃ C f, Trace js C f ∧ (∀ t, f t ≤ 2) ∧ C ≤ K := by
  simp only [TwoProcessorTaskSizeTotalCompletionFeasible, FitsOnTwoProcessors, trace_iff,
    Finset.sum_filter, busy]
  constructor
  · rintro ⟨s, h, hc⟩; exact ⟨_, _, ⟨s, rfl, rfl⟩, h, hc⟩
  · rintro ⟨_, _, ⟨s, rfl, rfl⟩, h, hc⟩; exact ⟨s, h, hc⟩

private theorem Trace.done {js C f} (h : Trace js C f) {t : ℕ} (ht : C ≤ t) : f t = 0 := by
  induction h with
  | nil => rfl
  | cons s p k _ ih => simp [busy, show ¬ t < s + p by omega, ih (by omega)]

private theorem busy_sum (s p n : ℕ) (h : s + p ≤ n) :
    ∑ t ∈ Finset.range n, busy s p 1 t = p := by
  have he : (Finset.range n).filter (fun t => s ≤ t ∧ t < s + p) = Finset.Ico s (s + p) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  simp only [busy, Finset.sum_boole, he, Nat.card_Ico, Nat.cast_id]
  omega

private theorem area {xs : List ℕ} {C f} (h : Trace (batch xs).jobs C f) {n : ℕ} (hn : C ≤ n) :
    ∑ t ∈ Finset.range n, f t = 2 * (batch xs).half := by
  induction xs generalizing C f with
  | nil => cases h; simp [batch]
  | cons a xs ih =>
    cases h with
    | cons r _ _ h =>
      cases h with
      | cons s _ _ h =>
        simp only [Finset.sum_add_distrib, batch, extendBatch]
        rw [busy_sum _ _ _ (by omega), busy_sum _ _ _ (by omega), ih h (by omega)]
        omega

private theorem work_le {xs : List ℕ} {C f} (h : Trace (batch xs).jobs C f) (u v : ℕ)
    (hf : ∀ t, f t ≤ slot u t + slot v t) : 2 * (batch xs).half ≤ u + v := by
  let n := C + u + v
  have hs (w : ℕ) (hw : w ≤ n) : ∑ t ∈ Finset.range n, slot w t = w := by
    simpa [busy, slot] using busy_sum 0 w n (by omega)
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun t _ => hf t)
  rw [area h (by unfold n; omega), Finset.sum_add_distrib, hs u (by unfold n; omega),
    hs v (by unfold n; omega)] at hh
  exact hh

/-! ### Schedules attaining the bound -/

-- Two overlapping jobs must both fit at the later start. At the first window end at
-- least one must be done, and at the second both must be done. Equality of the sums
-- therefore matches the window ends to the finishes, up to swapping the two jobs.
private theorem window_end (r s p q u v : ℕ) (hr : r < s + q) (hs : s < r + p)
    (hp : 0 < p) (hq : 0 < q) (he : u + v = r + p + (s + q))
    (h : ∀ t, busy r p 1 t + busy s q 1 t ≤ slot u t + slot v t) :
    u = r + p ∨ u = s + q := by
  have lo := h (max r s)
  simp only [busy, slot, le_max_left, le_max_right, show max r s < r + p by omega,
    show max r s < s + q by omega, and_self, ↓reduceIte] at lo
  have huv : max r s < min u v := by split_ifs at lo <;> omega
  have hi := h (max u v)
  simp [busy, slot, show r ≤ max u v by omega, show s ≤ max u v by omega] at hi
  have hmax : r + p ≤ max u v ∧ s + q ≤ max u v := by omega
  have mid := h (min u v)
  simp [busy, slot, show r ≤ min u v by omega, show s ≤ min u v by omega] at mid
  split_ifs at mid <;> omega

-- The first window's deviation from half the work is twice a sublist sum minus the
-- input sum. With equal windows this sublist solves PARTITION.
private theorem tight {xs : List ℕ} {C f} (h : Trace (batch xs).jobs C f)
    (hf : ∀ t, f t ≤ 2) (hc : C ≤ (batch xs).cost) :
    C = (batch xs).cost ∧ ∀ u v, u + v = 2 * (batch xs).half →
      (∀ t, f t ≤ slot u t + slot v t) →
      ∃ l : List ℕ, l.Sublist xs ∧ u + xs.sum = (batch xs).half + 2 * l.sum := by
  induction xs generalizing C f with
  | nil =>
    cases h
    refine ⟨rfl, fun u v he _ => ⟨[], .slnil, ?_⟩⟩
    simp only [batch, List.sum_nil] at he ⊢
    omega
  | cons a xs ih =>
    cases h with
    | cons r _ _ h =>
      cases h with
      | @cons _ D g s _ _ h =>
        simp only [batch, extendBatch] at hc ⊢
        have small : r + s + D ≤ (batch xs).cost + 2 * (batch xs).half := by omega
        have windows (t : ℕ) : g t ≤ slot r t + slot s t := by
          by_cases ht : D ≤ t
          · rw [h.done ht]; exact Nat.zero_le _
          have hp : t < span (batch xs) := by unfold span; omega
          have ht' := hf t
          simp only [slot, busy, show t < r + (span (batch xs) + 2 * a) by omega,
            show t < s + span (batch xs) by omega, and_true] at ht' ⊢
          split_ifs at * <;> omega
        have hw := work_le h r s windows
        obtain ⟨hd, pick⟩ := ih h (fun t => by specialize hf t; dsimp only at hf; omega) (by omega)
        refine ⟨by omega, fun u v he hu => ?_⟩
        have hp : r + s < span (batch xs) := by unfold span; omega
        have order := window_end r s (span (batch xs) + 2 * a) (span (batch xs)) u v
          (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by
            specialize hu t; omega)
        rcases order with hu' | hu'
        · obtain ⟨l, hl, hl'⟩ := pick r s (by omega) windows
          refine ⟨a :: l, hl.cons_cons _, ?_⟩
          simp only [List.sum_cons]; omega
        · obtain ⟨l, hl, hl'⟩ := pick s r (by omega) (fun t => by rw [add_comm]; exact windows t)
          refine ⟨l, hl.cons _, ?_⟩
          simp only [List.sum_cons]; omega

private theorem extend_trace {b : Batch} {r s : ℕ} (a : ℕ) (he : r + s = 2 * b.half)
    (h : Trace b.jobs b.cost (fun t => slot r t + slot s t)) :
    Trace (extendBatch a b).jobs (extendBatch a b).cost
      (fun t => slot (r + (span b + 2 * a)) t + slot (s + span b) t) := by
  have join (s p t : ℕ) : busy s p 1 t + slot s t = slot (s + p) t := by
    unfold busy slot
    split_ifs <;> omega
  have ht := Trace.cons r (span b + 2 * a) 1 (Trace.cons s (span b) 1 h)
  have hc : r + (span b + 2 * a) + (s + span b + b.cost) = (extendBatch a b).cost := by
    simp only [extendBatch]; omega
  rw [hc] at ht
  convert ht using 1
  · rfl
  funext t
  rw [← join, ← join]
  omega

private theorem realize {l xs : List ℕ} (hl : l.Sublist xs) :
    ∃ u v, u + v = 2 * (batch xs).half ∧ u + xs.sum = (batch xs).half + 2 * l.sum ∧
      Trace (batch xs).jobs (batch xs).cost (fun t => slot u t + slot v t) := by
  induction hl with
  | slnil => exact ⟨0, 0, rfl, rfl, by simpa [slot, batch] using Trace.nil⟩
  | @cons l xs a _ ih =>
    obtain ⟨r, s, he, hp, ht⟩ := ih
    have hh := extend_trace (b := batch xs) (r := s) (s := r) a (by omega) (by
      simpa only [add_comm] using ht)
    refine ⟨r + span (batch xs), s + (span (batch xs) + 2 * a), ?_, ?_, ?_⟩
    · simp only [batch, extendBatch]; omega
    · simp only [batch, extendBatch, List.sum_cons]; omega
    · simpa only [batch, add_comm] using hh
  | @cons_cons l xs a _ ih =>
    obtain ⟨r, s, he, hp, ht⟩ := ih
    refine ⟨_, _, ?_, ?_, extend_trace (b := batch xs) a he ht⟩ <;>
      simp only [batch, extendBatch, List.sum_cons] <;> omega

private theorem correct (xs : List ℕ) :
    TwoProcessorTaskSizeTotalCompletionFeasible (finish (batch xs)) ↔ PartitionFeasible xs := by
  unfold finish
  rw [feasible_iff]
  constructor
  · rintro ⟨C, f, tr, hf, hc⟩
    cases tr with
    | @cons _ D g s _ _ h =>
      have hwin (t : ℕ) : g t ≤ slot s t + slot s t := by
        by_cases ht : D ≤ t
        · rw [h.done ht]; exact Nat.zero_le _
        have hp : t < s + span (batch xs) := by unfold span at *; omega
        specialize hf t
        simp only [busy, hp, and_true, slot] at hf ⊢
        split_ifs at * <;> omega
      have hw := work_le h s s hwin
      have h2 (t : ℕ) : g t ≤ 2 := by specialize hf t; dsimp only at hf; omega
      obtain ⟨hd, pick⟩ := tight h h2 (by omega)
      obtain ⟨l, hl, he⟩ := pick s s (by omega) hwin
      exact ⟨l, hl, by omega⟩
  · rintro ⟨l, hl, he⟩
    obtain ⟨u, v, hw, hp, ht⟩ := realize hl
    refine ⟨_, _, Trace.cons u (span (batch xs)) 2 ht, fun t => ?_, by omega⟩
    simp only [busy, slot]; split_ifs <;> omega

private theorem valid (xs : List ℕ) : WellFormed (finish (batch xs)) := by
  have aux : ∀ j ∈ (batch xs).jobs, j.2 = 1 := by
    induction xs with
    | nil => simp [batch]
    | cons a xs ih =>
      simp only [batch, extendBatch, List.forall_mem_cons]
      exact ⟨trivial, trivial, ih⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · simp
  · simp [aux j hj]

/-! ### One binary step

The state consists of three frames (unconsumed input, half-work, cost) and the encoded job
list. The PARTITION membership reduction already computes a sum in its first output frame.
Using that frame on two entries gives binary addition without a new arithmetic machine.
-/

open Computability BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

private def Binary (n : Bits → ℕ) := IsPolyTime (fun z => encodeNat (n z))

private theorem read_binary {f : Bits → Bits} (hf : IsPolyTime f) :
    Binary (fun z => decodeNat (f z)) := by
  simpa only [Binary, Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem Binary.add {m n : Bits → ℕ} (hm : Binary m) (hn : Binary n) :
    Binary (fun z => m z + n z) := by
  have hp : IsPolyTime fun z => bitEncode [m z, n z] := polyPack hm (polyPack hn (polyConst []))
  have hh := (hp.comp MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  simpa only [Binary, Function.comp_def, reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, List.sum_cons, List.sum_nil, add_zero]
    using hh

private def state (x : Bits) (b : Batch) : Bits :=
  delimit x ++ (delimit (encodeNat b.half) ++ (delimit (encodeNat b.cost) ++ bitEncode b.jobs))

private def halfReg (z : Bits) := decodeNat (firstFrame (afterFrame z))
private def costReg (z : Bits) := decodeNat (firstFrame (afterFrame (afterFrame z)))
private def jobReg (z : Bits) := afterFrame (afterFrame (afterFrame z))
private def spanReg (z : Bits) := costReg z + 2 * halfReg z + 1

private theorem registers :
    Binary halfReg ∧ Binary costReg ∧ IsPolyTime jobReg ∧ Binary spanReg := by
  have hh : Binary halfReg := read_binary (polyAfterFrame.comp polyFirstFrame)
  have ha := polyAfterFrame.comp polyAfterFrame
  have hc : Binary costReg := read_binary (ha.comp polyFirstFrame)
  have one : Binary (fun _ => 1) := polyConst (encodeNat 1)
  refine ⟨hh, hc, ha.comp polyAfterFrame, ?_⟩
  unfold spanReg
  simp only [two_mul]
  exact (hc.add (hh.add hh)).add one

private def pushJob (p k : ℕ) (js : Bits) := delimit (delimit (encodeNat p) ++ encodeNat k) ++ js

private def advance (z : Bits) : Bits :=
  let x := firstFrame z
  if x.isEmpty then z else
    let a := decodeNat (firstFrame x)
    let p := spanReg z
    let h := halfReg z + p + a
    let c := costReg z + 2 * h
    delimit (afterFrame x) ++ (delimit (encodeNat h) ++ (delimit (encodeNat c) ++
      pushJob (p + 2 * a) 1 (pushJob p 1 (jobReg z))))

private def output (z : Bits) : Bits :=
  delimit (pushJob (spanReg z) 2 (jobReg z)) ++ encodeNat (spanReg z + halfReg z + costReg z)

private theorem polyAdvance : IsPolyTime advance := by
  obtain ⟨hh, hc, hj, hp⟩ := registers
  have ha := read_binary (polyFirstFrame.comp polyFirstFrame)
  have h := (hh.add hp).add ha
  have one := polyConst (encodeNat 1)
  unfold advance
  simp only [pushJob, two_mul]
  exact polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack h (polyPack (hc.add (h.add h))
      (polyPack (polyPack (hp.add (ha.add ha)) one) (polyPack (polyPack hp one) hj)))))

private theorem polyOutput : IsPolyTime output := by
  obtain ⟨hh, hc, hj, hp⟩ := registers
  exact polyPack (polyPack (polyPack hp (polyConst (encodeNat 2))) hj) ((hp.add hh).add hc)

private theorem pushJob_code (p k : ℕ) (js : List (ℕ × ℕ)) :
    pushJob p k (bitEncode js) = bitEncode ((p, k) :: js) := by
  rw [bitEncode_cons]
  rfl

private theorem advance_state (p x : Bits) (b : Batch) :
    advance (state (delimit p ++ x) b) = state x (extendBatch (decodeNat p) b) := by
  have hn : (delimit p ++ x).isEmpty = false := by
    cases p <;> rfl
  simp only [advance, spanReg, halfReg, costReg, jobReg, state, firstFrame_delimit,
    afterFrame_delimit, hn, Bool.false_eq_true, ↓reduceIte, decode_encodeNat, extendBatch,
    span, pushJob_code]

private theorem output_state (b : Batch) : output (state [] b) = bitEncode (finish b) := by
  simp only [output, spanReg, halfReg, costReg, jobReg, state, firstFrame_delimit,
    afterFrame_delimit, decode_encodeNat, finish, span, pushJob_code]
  rfl

/-! ### Quadratic workspace

After reading `m` bits, both registers fit in `5m` bits. Each step adds at most two
jobs, each with a binary processing time no longer than the new cost register.
-/

private def FitsSpace (m : ℕ) (b : Batch) : Prop :=
  b.half.size ≤ 5 * m ∧ b.cost.size ≤ 5 * m ∧ (bitEncode b.jobs).length ≤ 50 * m ^ 2

private theorem FitsSpace.extend {m : ℕ} {b : Batch} (hb : FitsSpace m b) (p : Bits) :
    FitsSpace (m + (delimit p).length) (extendBatch (decodeNat p) b) := by
  obtain ⟨hh, hc, hj⟩ := hb
  let a := decodeNat p
  let n := m + (delimit p).length
  have ha : a.size ≤ p.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have hn : n = m + (2 * p.length + 1) := by simp [n, length_delimit]
  have hcost : (extendBatch a b).cost.size ≤ 5 * n := by
    let k := 5 * m + p.length + 1
    have h₁ := Nat.size_le.mp (show b.half.size ≤ k by unfold k; omega)
    have h₂ := Nat.size_le.mp (show b.cost.size ≤ k by unfold k; omega)
    have h₃ := Nat.size_le.mp (show a.size ≤ k by unfold k; omega)
    refine le_trans (b := k + 4) (Nat.size_le.mpr ?_) (by unfold k; omega)
    rw [pow_add]
    simp only [extendBatch, span]
    omega
  have bound (x : ℕ) (hx : x ≤ (extendBatch a b).cost) : x.size ≤ 5 * n :=
    (Nat.size_le_size hx).trans hcost
  refine ⟨bound _ (by simp only [extendBatch]; omega), hcost, ?_⟩
  have hx := bound (span b + 2 * a) (by simp only [extendBatch]; omega)
  have hy := bound (span b) (by simp only [extendBatch]; omega)
  have hm : 50 * m ^ 2 + 50 * n ≤ 50 * n ^ 2 := by
    have : m + 1 ≤ n := by omega
    nlinarith
  change (bitEncode (extendBatch a b).jobs).length ≤ 50 * n ^ 2
  simp only [extendBatch, bitEncode_cons, List.length_append, length_delimit,
    BinaryNatEncoding.bitEncode_pair_nat_length, Nat.size_one]
  omega

private theorem state_bound {m : ℕ} {b : Batch} (hb : FitsSpace m b) (x : Bits) :
    (delimit (state x b)).length ≤ 128 * (m + x.length + 1) ^ 2 := by
  obtain ⟨hh, hc, hj⟩ := hb
  simp only [state, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
  nlinarith

-- Store just the first frame of the workspace as data, leaving its suffix as padding.
private def step (z : Bits) : Bits :=
  (delimit (advance (firstFrame z)) ++ z).take z.length

private theorem step_length (z : Bits) : (step z).length = z.length := by
  simp [step]

/-- Truncation by XOR with zeros, as in `CSLibExt.Computability.Complexity.NPHardInBPP`,
keeps the length fixed on every input, including malformed states. -/
private theorem polyStep : IsPolyTime step := by
  have hz : IsPolyTime (fun z : Bits => List.replicate z.length false) := by
    simpa using polySize Polynomial.X
  have h := (polyPair hz (polyPack (polyFirstFrame.comp polyAdvance) isPolyTime_id)).comp
    ZipXor.isPolyTime_zipWith_xor
  convert h using 1
  funext z
  apply List.ext_getElem
  · simp [step_length]
  · intro i hi hi'
    simp [step, List.getElem_zipWith]

private theorem step_frame (z : Bits)
    (h : (delimit (advance (firstFrame z))).length ≤ z.length) :
    firstFrame (step z) = advance (firstFrame z) := by
  rw [step, List.take_append, List.take_of_length_le h, firstFrame_delimit]

-- The accumulator contains the entries seen so far in reverse order. Extra steps after
-- the last frame leave the payload unchanged, regardless of the workspace suffix.
private theorem run_steps (k : ℕ) (ps : List Bits) (xs : List ℕ) (m : ℕ) (z : Bits)
    (hk : ps.length ≤ k) (hb : FitsSpace m (batch xs))
    (hz : firstFrame z = state (ps.map delimit).flatten (batch xs))
    (hw : 128 * (m + (ps.map delimit).flatten.length + 1) ^ 2 ≤ z.length) :
    firstFrame (step^[k] z) = state [] (batch ((ps.map decodeNat).reverse ++ xs)) := by
  induction k generalizing ps xs m z with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      have ha : advance (firstFrame z) = state [] (batch xs) := by
        rw [hz]; simp [advance, state, firstFrame_delimit]
      have hs : firstFrame (step z) = state [] (batch xs) := by
        rw [step_frame, ha]
        rw [ha]
        exact (state_bound hb []).trans hw
      exact ih [] xs m (step z) (Nat.zero_le _) hb hs (by rwa [step_length])
    | cons p ps =>
      have ha : advance (firstFrame z) =
          state (ps.map delimit).flatten (batch (decodeNat p :: xs)) := by
        rw [hz, List.map_cons, List.flatten_cons, advance_state, batch]
      have hb' : FitsSpace (m + (delimit p).length) (batch (decodeNat p :: xs)) :=
        hb.extend p
      rw [List.map_cons, List.flatten_cons, List.length_append, ← add_assoc m] at hw
      have hs : firstFrame (step z) = state (ps.map delimit).flatten
          (batch (decodeNat p :: xs)) := by
        rw [step_frame, ha]
        rw [ha]
        exact (state_bound hb' _).trans hw
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih ps (decodeNat p :: xs) _ (step z) (by simpa using hk) hb' hs
        (by rwa [step_length])

/-! ### Reduction on arbitrary bit strings -/

private def initial (x : Bits) : Bits :=
  delimit (state x (batch [])) ++ List.replicate (128 * (x.length + 1) ^ 2) false

private theorem polyInitial : IsPolyTime initial := by
  have hpad : IsPolyTime (fun x : Bits => List.replicate (128 * (x.length + 1) ^ 2) false) := by
    convert polySize (Polynomial.C 128 * (Polynomial.X + 1) ^ 2) using 1
    funext x
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
  exact polyPack (polyPack isPolyTime_id (polyConst _)) hpad

-- On invalid list framing return the empty string, which lacks the target pair's first
-- delimiter. Valid frames are decoded even when their natural numbers are noncanonical.
private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then
    let z := initial x
    output (firstFrame (step^[(bitEncode z).length + 1] z))
  else []

private theorem polyReduce : IsPolyTime reduce := by
  have hi := IsPolyTime.iterate polyStep 0 (fun z => by simp [length_bitEncode_bits, step_length])
  have hrun := ((polyInitial.comp hi).comp polyFirstFrame).comp polyOutput
  have h := polyIte (polyDecodable_list polyDecodable_nat id isPolyTime_id) hrun (polyConst [])
  unfold reduce
  simpa only [Function.comp_def, id_eq] using h

private theorem reduce_some {x : Bits} {xs : List ℕ} (h : bitDecode x = some xs) :
    reduce x = bitEncode (finish (batch xs.reverse)) := by
  simp only [reduce, h, Option.isSome_some, ↓reduceIte]
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hx : x = (ps.map delimit).flatten := blocks_decode_sound hp
  have hw : 128 * (x.length + 1) ^ 2 ≤ (initial x).length := by
    simp [initial]
  have hk : ps.length ≤ (bitEncode (initial x)).length + 1 := by
    rw [length_bitEncode_bits]
    have hl : ps.length ≤ x.length := hx ▸ length_le_length_flatten_delimit ps
    have : x.length ≤ (initial x).length := by
      simp only [initial, state, List.length_append, length_delimit]
      omega
    omega
  have hz : firstFrame (initial x) = state (ps.map delimit).flatten (batch []) := by
    rw [initial, firstFrame_delimit, ← hx]
  rw [run_steps _ ps [] 0 _ hk (by simp [FitsSpace, batch]; rfl) hz (by simpa [← hx] using hw),
    List.append_nil, output_state]

private theorem partition_reduction : Cslib.Complexity.PolyManyOneRed partitionDec
    twoProcessorTaskSizeTotalCompletionDec := by
  classical
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, reduce, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some xs =>
    rw [reduce_some hx]
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hx, twoProcessorTaskSizeTotalCompletionDec, bitDecode_bitEncode,
      decide_eq_true_eq, valid, true_and, correct]
    constructor
    · rintro ⟨l, hl, he⟩
      exact ⟨l.reverse, hl.reverse, by simpa using he⟩
    · rintro ⟨l, hl, he⟩
      exact ⟨l.reverse, by simpa using hl.reverse, by simpa using he⟩

/-- **SAT reduces to TWO-PROCESSOR TASKS, TOTAL COMPLETION TIME `P2|size_i|ΣC_i`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lee and Cai (1999), as recorded in the Brucker-Knust
classification. -/
public theorem satDec_polyManyOneRed_twoProcessorTaskSizeTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorTaskSizeTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ cook_levin_SAT_np_complete.1) partition_reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeTotalCompletion

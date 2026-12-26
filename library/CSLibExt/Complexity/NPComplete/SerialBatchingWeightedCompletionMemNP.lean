/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2

/-!
# Serial batching with weighted completion times is in NP

Use setup start times as batch labels. In a schedule meeting the budget, every job that
finishes after the budget has weight zero. Group these jobs into a single final batch
starting one unit beyond the budget. This bounds the labels even with arbitrary idle time.

For each job the witness lists the processing times contributing to its batch, padded
with zeros at the other positions. Two nested simultaneous scans check the lists against
the jobs and the batch labels. A separate list repeats each job's weighted charge so the
verifier can sum the charges, just as it sums the processing times, by reading the target
field of the PARTITION reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

private abbrev Instance := SerialBatchingWeightedCompletionInstance

private theorem bounded_starts {i : Instance} (hs : WellFormed i)
    (hf : SerialBatchingWeightedCompletionFeasible i) :
    ∃ t : Fin (numJobs i) → ℕ, (∀ j, t j ≤ i.2.2 + 1) ∧ IsBatchSchedule i t id ∧
      ∑ j, weight i j * completion i t id j ≤ i.2.2 := by
  obtain ⟨b, S, h, hc⟩ := hf
  let c := completion i b S
  let t := fun j => if c j ≤ i.2.2 then S (b j) else i.2.2 + 1
  have lt (j) : S (b j) < c j := by
    unfold WellFormed at hs
    unfold c completion batchCompletion
    omega
  have before (j k) (hj : S (b j) ≤ S (b k)) (hne : b j ≠ b k) : c j ≤ S (b k) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h j k hlt
    · exact False.elim ((lt k).not_ge ((h k j hgt).trans hj))
  have bound (j) : t j ≤ i.2.2 + 1 := by
    have := lt j
    unfold t
    split <;> omega
  have same (j) (hj : c j ≤ i.2.2) : completion i t id j = c j := by
    have eq (k) : t k = t j ↔ b k = b j := by
      constructor
      · intro he
        have e : S (b k) = S (b j) := by
          have := lt j
          simp only [t, ite_eq_left hj] at he
          split at he <;> omega
        by_contra hn
        exact (lt k).not_ge ((before k j e.le hn).trans e.ge)
      · intro e
        simp only [t, c, completion, e]
    simp only [c, completion, batchCompletion, id_eq, Finset.sum_filter, eq]
    rw [show t j = S (b j) from ite_eq_left hj]
  refine ⟨t, bound, ?_, le_trans (Finset.sum_le_sum ?_) hc⟩
  · intro j k hjk
    have hj : c j ≤ i.2.2 := by
      by_contra hn
      exact hjk.not_ge (by simpa only [t, ite_eq_right hn] using bound k)
    change completion i t id j ≤ t k
    rw [same j hj]
    by_cases hk : c k ≤ i.2.2
    · simp only [t, ite_eq_left hj, ite_eq_left hk] at hjk ⊢
      exact before j k hjk.le (fun e => hjk.ne (congrArg S e))
    · simpa only [t, ite_eq_right hk] using Nat.le_succ_of_le hj
  · intro j _
    by_cases hw : weight i j = 0
    · simp [hw]
    have hj : c j ≤ i.2.2 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)).trans
      ((Finset.single_le_sum (f := fun k => weight i k * c k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans hc)
    rw [same j hj]

-- The four fields are setup start, processing time, weighted charge and batch contributions.
private abbrev Entry := ℕ × ℕ × ℕ × List ℕ
private abbrev Witness := List Entry × List ℕ

private def part (t : ℕ) (e : Entry) := if e.1 = t then e.2.1 else 0

private def endTime (s : ℕ) (e : Entry) := e.1 + s + e.2.2.2.sum

private def accounts (s : ℕ) (es : List Entry) (job : ℕ × ℕ) (e : Entry) : Prop :=
  e.2.1 = job.1 ∧ e.2.2.1 = job.2 * endTime s e ∧
    (∀ d ∈ es, e.1 < d.1 → endTime s e ≤ d.1) ∧ es.map (part e.1) = e.2.2.2

private def accepts (i : Instance) (w : Witness) : Prop :=
  WellFormed i ∧ List.Forall₂ (accounts i.1 w.1) i.2.1 w.1 ∧
    w.1.map (fun e => e.2.2.1) = w.2 ∧ w.2.sum ≤ i.2.2

private theorem indexed_accounts {i : Instance} {f : Fin (numJobs i) → Entry} :
    List.Forall₂ (accounts i.1 (List.ofFn f)) i.2.1 (List.ofFn f) ↔
      ∀ j, accounts i.1 (List.ofFn f) (i.2.1.get j) (f j) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hl, h⟩ ⟨j, hj⟩
    simpa using h j hj (hl ▸ hj)
  · intro h
    refine ⟨by simp [numJobs], fun j hj _ => ?_⟩
    simpa using h ⟨j, hj⟩

private theorem schedule_of_accepts {i : Instance} {w : Witness} (h : accepts i w) :
    SerialBatchingWeightedCompletionFeasible i := by
  obtain ⟨es, costs⟩ := w
  simp only [accepts] at h
  obtain ⟨_, ha, rfl, hb⟩ := h
  let f : Fin (numJobs i) → Entry := fun j => es.get (j.cast ha.length_eq)
  have he : es = List.ofFn f := (List.ofFn_get es).symm.trans
    (List.ofFn_congr ha.length_eq.symm es.get)
  rw [he] at ha hb
  have hj := indexed_accounts.mp ha
  let t := fun j => (f j).1
  have hend (j) : endTime i.1 (f j) = completion i t id j := by
    unfold endTime
    rw [← (hj j).2.2.2, List.map_ofFn, List.sum_ofFn]
    simp only [completion, batchCompletion, Finset.sum_filter, Function.comp_apply, part, t,
      id_eq, fun k => (hj k).1, proc]
  refine ⟨t, id, ?_, ?_⟩
  · intro j k hlt
    change completion i t id j ≤ t k
    rw [← hend]
    exact (hj j).2.2.1 (f k) (List.mem_ofFn.mpr ⟨k, rfl⟩) hlt
  · rw [List.map_ofFn, List.sum_ofFn] at hb
    simpa only [Function.comp_apply, fun j => (hj j).2.1, hend, weight] using hb

private def charges (i : Instance) (t : Fin (numJobs i) → ℕ) (j : Fin (numJobs i)) :=
  weight i j * completion i t id j

private def entries (i : Instance) (t : Fin (numJobs i) → ℕ) (j : Fin (numJobs i)) : Entry :=
  (t j, proc i j, charges i t j, List.ofFn fun k => if t k = t j then proc i k else 0)

private def recordSchedule (i : Instance) (t : Fin (numJobs i) → ℕ) : Witness :=
  (List.ofFn (entries i t), List.ofFn (charges i t))

private theorem accepts_record {i : Instance} {t : Fin (numJobs i) → ℕ} (hs : WellFormed i)
    (ht : IsBatchSchedule i t id) (hb : ∑ j, charges i t j ≤ i.2.2) :
    accepts i (recordSchedule i t) := by
  refine ⟨hs, indexed_accounts.mpr ?_, ?_, by simpa [recordSchedule, List.sum_ofFn] using hb⟩
  · intro j
    have he : endTime i.1 (entries i t j) = completion i t id j := by
      simp [endTime, entries, completion, batchCompletion, Finset.sum_filter, List.sum_ofFn]
    refine ⟨rfl, by rw [he]; rfl, ?_, ?_⟩
    · intro d hd hlt
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
      rw [he]
      exact ht j k hlt
    · rw [List.map_ofFn]
      rfl
  · simp only [recordSchedule, List.map_ofFn]
    rfl

/-! ### Checking the raw strings -/

open Computability

private def amount (xs : Bits) : Bits := firstFrame (Partition.reduceToSubsetSum xs)

private theorem amount_spec {xs : Bits} {l : List ℕ} (h : bitDecode xs = some l) :
    decodeNat (amount xs) = l.sum := by
  simp [amount, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

private def checkPart (interval d v : Bits) : Bool :=
  let t := firstFrame interval
  let u := firstFrame d
  (!decide (decodeNat t < decodeNat u) ||
    !decide (decodeNat u < decodeNat (afterFrame interval))) &&
    decide (decodeNat (if decide (decodeNat u = decodeNat t) then firstFrame (afterFrame d)
      else []) = decodeNat v)

private def checkAccount (context job e : Bits) : Bool :=
  let s := firstFrame context
  let t := firstFrame e
  let vs := afterFrame (afterFrame (afterFrame e))
  let z := encodeNat (decodeNat (encodeNat (decodeNat t + decodeNat s)) + decodeNat (amount vs))
  decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (firstFrame job)) &&
    (decide (decodeNat (firstFrame (afterFrame (afterFrame e))) =
      decodeNat (encodeNat (decodeNat (afterFrame job) * decodeNat z))) &&
      all2 checkPart (delimit t ++ z) (afterFrame context) vs)

private def checkCharge (_ e v : Bits) :=
  decide (decodeNat (firstFrame (afterFrame (afterFrame e))) = decodeNat v)

private def inspect (x w : Bits) : Bool :=
  let s := firstFrame x
  let es := firstFrame w
  (bitDecode (α := Instance) x).isSome && ((bitDecode (α := Witness) w).isSome &&
    (decide (decodeNat [] < decodeNat s) &&
      (all2 checkAccount (delimit s ++ es) (firstFrame (afterFrame x)) es &&
        (all2 checkCharge [] es (afterFrame w) &&
          !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (amount (afterFrame w)))))))

private theorem paired {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys c : Bits} {as : List α} {bs : List β} {p : Bits → Bits → Bits → Bool}
    (r : α → β → Prop) (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (hp : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (p c x y = true ↔ r a b)) :
    all2 p c xs ys = true ↔ List.Forall₂ r as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (r a b)) hx hy (by
    intro x y a b ha hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hp x y a b ha hb]), List.forall₂_iff_zip]
  simp [List.all_eq_true, Prod.forall]

private theorem account_spec {s es job e : Bits} {u : ℕ} {l : List Entry} {a : ℕ × ℕ} {r : Entry}
    (hs : decodeNat s = u) (hl : bitDecode es = some l) (ha : bitDecode job = some a)
    (hr : bitDecode e = some r) :
    checkAccount (delimit s ++ es) job e = true ↔ accounts u l a r := by
  obtain ⟨hp, hw⟩ := decode_pair_fields ha
  obtain ⟨ht, he⟩ := decode_pair_fields hr
  obtain ⟨hq, he⟩ := decode_pair_fields he
  obtain ⟨hc, hv⟩ := decode_pair_fields he
  have num {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n := Option.some.inj h
  simp only [checkAccount, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    decide_eq_true_eq, num hp, num hw, num ht, num hq, num hc, hs, amount_spec hv,
    decode_encodeNat, accounts, endTime]
  rw [paired (fun d v => (r.1 < d.1 → endTime u r ≤ d.1) ∧ part r.1 d = v) hl hv,
    List.forall₂_and_left, ← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq]
  · rfl
  intro d v b n hd hn
  obtain ⟨hu, hd'⟩ := decode_pair_fields hd
  have hq' := (decode_pair_fields hd').1
  by_cases h : b.1 = r.1 <;>
    simp [checkPart, num ht, num hu, num hn, num hq', endTime, part, h,
      show decodeNat [] = 0 from rfl, or_iff_not_imp_left]

private theorem inspect_spec {x w : Bits} {i : Instance} {v : Witness}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    inspect x w = true ↔ accepts i v := by
  obtain ⟨hs, hrest⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hrest
  obtain ⟨he, hv⟩ := decode_pair_fields hw
  have hz : decodeNat (firstFrame x) = i.1 := Option.some.inj hs
  have hb : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  simp only [inspect, Bool.and_eq_true]
  rw [paired (accounts i.1 v.1) hj he (fun _ _ _ _ => account_spec hz he),
    paired (fun e n => e.2.2.1 = n) he hv,
    ← List.forall₂_map_left_iff (R := Eq) (f := fun e : Entry => e.2.2.1), List.forall₂_eq_eq_eq]
  · simp [hx, hw, amount_spec hv, hb, hz, show decodeNat [] = 0 from rfl, accepts, WellFormed]
  intro e y a b ha hy
  have hc := (decode_pair_fields (decode_pair_fields (decode_pair_fields ha).2).2).1
  change some (decodeNat _) = some _ at hc hy
  simp [checkCharge, Option.some.inj hc, Option.some.inj hy]

/-! ### Polynomial running time -/

open IsPolyTime (combine)

private theorem polyAmount : IsPolyTime amount :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem part_time : IsPolyTime fun x => checkPart (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have ht := polyFirstFrame.comp polyFirstFrame
  have hd := polyAfterFrame.comp polyFirstFrame
  have hu := hd.comp polyFirstFrame
  have hq := (hd.comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and (combine Bool.or (polyNotB (polyNatLt ht hu))
    (polyNotB (polyNatLt hu (polyFirstFrame.comp polyAfterFrame))))
    (polyNatEq (polyIte (polyNatEq hu ht) hq (polyConst [])) (polyAfterFrame.comp polyAfterFrame))

private theorem account_time : IsPolyTime fun x => checkAccount (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have he := polyAfterFrame.comp polyAfterFrame
  have ht := he.comp polyFirstFrame
  have hr := he.comp polyAfterFrame
  have hc := hr.comp polyAfterFrame
  have hv := hc.comp polyAfterFrame
  have hz := polyEncodeAdd (polyEncodeAdd ht (polyFirstFrame.comp polyFirstFrame))
    (hv.comp polyAmount)
  have hw := polyEncodeMul (ha.comp polyAfterFrame) hz
  have hp := polyAll2 (P := checkPart) part_time (polyPack ht hz)
    (polyFirstFrame.comp polyAfterFrame) hv
  exact combine Bool.and (polyNatEq (hr.comp polyFirstFrame) (ha.comp polyFirstFrame))
    (combine Bool.and (polyNatEq (hc.comp polyFirstFrame) hw) hp)

private theorem verifier_time : IsPolyTime (fun q : Bits × Bits => inspect q.1 q.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs := hx.comp polyFirstFrame
  have hr := hx.comp polyAfterFrame
  have he := hw.comp polyFirstFrame
  have hv := hw.comp polyAfterFrame
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have hentry : PolyDecodable Entry :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hl))
  have hcert : PolyDecodable Witness := polyDecodable_prod (polyDecodable_list hentry) hl
  have hc : IsPolyTime fun x => checkCharge (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    polyNatEq ((((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame).comp
      polyAfterFrame).comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hbudget := polyNotB (polyNatLt (hr.comp polyAfterFrame) (hv.comp polyAmount))
  have hcosts := polyAll2 (P := checkCharge) hc (polyConst []) he hv
  have hjobs := polyAll2 (P := checkAccount) account_time (polyPack hs he)
    (hr.comp polyFirstFrame) he
  have h := combine Bool.and (hi _ hx) (combine Bool.and (hcert _ hw)
    (combine Bool.and (polyNatLt (polyConst []) hs)
      (combine Bool.and hjobs (combine Bool.and hcosts hbudget))))
  apply polyFromRaw (f := fun x => inspect (unframeBits (firstFrame x))
    (unframeBits (afterFrame x))) h
  rintro ⟨x, w⟩
  change inspect (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = inspect x w
  simp [unframeBits_encode]

/-! ### Size of the witness -/

open Cslib.Complexity.FramedCNF Polynomial

private theorem input_sizes {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.2.2 < 2 ^ (x.length + 1) ∧ ∀ j, (proc i j).size ≤ x.length + 2 := by
  have width {z : Bits} {n : ℕ} (h : bitDecode z = some n) : n.size ≤ z.length + 1 := by
    have hn : decodeNat z = n := Option.some.inj h
    simpa only [normalizeNat_eq_encode_decode, hn, BinaryNatEncoding.length_encodeNat] using
      length_normalizeNat_le z
  obtain ⟨s, rest, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨jobs, k, rfl, hj, hk⟩ := decoded_pair_parts hr
  simp only [List.length_append, length_delimit]
  constructor
  · exact Nat.size_le.mp ((width hk).trans (by omega))
  intro j
  let f := fun a : ℕ × ℕ => a.1.size - 1
  have hsum : (i.2.1.map f).sum ≤ jobs.length := by
    apply sum_le_of_decode f _ hj
    rintro _ ⟨p, w⟩ h
    obtain ⟨q, z, rfl, hp, _⟩ := decoded_pair_parts h
    have := width hp
    simp only [f, List.length_append, length_delimit]
    omega
  have h : (proc i j).size - 1 ≤ jobs.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := f) (i.2.1.get_mem j))).trans hsum
  omega

private noncomputable def allowance : Polynomial ℕ :=
  let field := 2 * (X + 2) + 1
  let row := 3 * field + X * field
  2 * (X * (2 * row + 1)) + 1 + X * field

private theorem record_size {x : Bits} {i : Instance} {t : Fin (numJobs i) → ℕ}
    (hx : bitDecode x = some i) (ht : ∀ j, t j ≤ i.2.2 + 1)
    (hb : ∑ j, charges i t j ≤ i.2.2) :
    (bitEncode (recordSchedule i t)).length ≤ allowance.eval x.length := by
  obtain ⟨hk, hp⟩ := input_sizes hx
  have hn : numJobs i ≤ x.length := decoded_middle_list_length_le hx
  let m := x.length + 2
  let d := 2 * m + 1
  have small (a) (h : a ≤ i.2.2 + 1) : a.size ≤ m := by
    apply Nat.size_le.mpr
    unfold m
    rw [show x.length + 2 = (x.length + 1) + 1 from rfl, pow_succ]
    omega
  have hc (j) : (charges i t j).size ≤ m := by
    apply small
    exact (Finset.single_le_sum (f := charges i t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans (Nat.le_succ_of_le hb)
  have vec (f : Fin (numJobs i) → ℕ) (hf : ∀ j, (f j).size ≤ m) :
      (bitEncode (List.ofFn f)).length ≤ x.length * d := by
    refine (list_nat_encode_length_le _ m ?_).trans (Nat.mul_le_mul_right d ?_)
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hf j
    · simpa only [List.length_ofFn] using hn
  have row (j) : (bitEncode (entries i t j)).length ≤ 3 * d + x.length * d := by
    have hv := vec (fun k => if t k = t j then proc i k else 0) (by
      intro k
      split
      · exact hp k
      · simp)
    have hs := small _ (ht j)
    have hq := hp j
    have hw := hc j
    change (delimit (bitEncode (t j)) ++ (delimit (bitEncode (proc i j)) ++
      (delimit (bitEncode (charges i t j)) ++ bitEncode (List.ofFn fun k =>
        if t k = t j then proc i k else 0)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only [d, m] at *
    omega
  let es := List.ofFn (entries i t)
  have hrows : (bitEncode es).length ≤ x.length * (2 * (3 * d + x.length * d) + 1) := by
    change ((es.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (2 * (3 * d + x.length * d) + 1) ?_).trans ?_
    · simp only [List.mem_map, forall_exists_index, and_imp, es, List.mem_ofFn]
      rintro _ _ _ _ j rfl rfl rfl rfl
      rw [length_delimit]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (row j)) _
    · simpa only [smul_eq_mul, List.length_map, es, List.length_ofFn] using
        Nat.mul_le_mul_right (2 * (3 * d + x.length * d) + 1) hn
  change (delimit (bitEncode es) ++ bitEncode (List.ofFn (charges i t))).length ≤ _
  rw [List.length_append, length_delimit]
  simp only [allowance, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrows) 1) (vec _ hc)

/-- **SERIAL-BATCHING TOTAL WEIGHTED COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem serialBatchingWeightedCompletion_mem_NP :
    serialBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨allowance, _, verifier_time, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [serialBatchingWeightedCompletionDec, hx, inspect]
  | some i =>
    simp only [serialBatchingWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hs, hf⟩
      obtain ⟨t, ht, h, hb⟩ := bounded_starts hs hf
      exact ⟨bitEncode (recordSchedule i t), record_size hx ht hb,
        (inspect_spec hx (bitDecode_bitEncode _)).mpr (accepts_record hs h hb)⟩
    · rintro ⟨w, _, hw⟩
      cases hv : bitDecode (α := Witness) w with
      | none => simp [inspect, hv] at hw
      | some v =>
        have h := (inspect_spec hx hv).mp hw
        exact ⟨h.1, schedule_of_accepts h⟩

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

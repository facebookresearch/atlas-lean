/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Algebra.BigOperators.Fin

/-!
# Serial batching with a bound on the weight of late jobs belongs to NP

Use the start of setup as the batch identifier. In input order, each job reports this start,
the completion of its batch and the contributions of all jobs to the batch's processing time.
The verifier checks the contributions, adds them to the start and setup time, and checks that
no later batch starts before this one finishes. A final sum charges the weight of a job exactly
when its due date precedes its completion.

Idle time and gaps in batch numbering need not be encoded: cap each setup start by the sum of
the durations of the earlier nonempty batches. Both bounds respect the order constraints, and
moving a job earlier cannot increase its charge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

open SerialBatchingWeightedCompletion
  (numJobs proc weight batchCompletion completion IsBatchSchedule)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)
open MinimumEquivalentDigraph (size_decodeNat_le)

private abbrev Inst := SerialBatchingWeightedLateJobsInstance
private abbrev Job (i : Inst) := Fin (numJobs i.1)

private def cost (i : Inst) (b : Job i → ℕ) (S : ℕ → ℕ) :=
  ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion i.1 b S j), weight i.1 j

private def horizon (i : Inst) := numJobs i.1 * i.1.1 + ∑ j, proc i.1 j

/-- Bound the schedule and relabel the batches by their setup starts. -/
private theorem bounded_schedule {i : Inst} (hw : WellFormed i)
    (hf : SerialBatchingWeightedLateJobsFeasible i) :
    ∃ b : Job i → ℕ, IsBatchSchedule i.1 b id ∧ cost i b id ≤ i.1.2.2 ∧
      ∀ j, completion i.1 b id j ≤ horizon i := by
  obtain ⟨b, S, hs, hk⟩ := hf
  let B := Finset.univ.image b
  let dur := fun k => i.1.1 + ∑ j ∈ Finset.univ.filter (fun j => b j = k), proc i.1 j
  let before := fun k => B.filter (· < k)
  let T := fun k => min (S k) (∑ l ∈ before k, dur l)
  have htotal : ∑ l ∈ B, dur l ≤ horizon i := by
    unfold dur horizon
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem b hj)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Finset.card_image_le.trans (by simp [numJobs]))) _
  have hend (j : Job i) : T (b j) + dur (b j) ≤
      ∑ l ∈ insert (b j) (before (b j)), dur l := by
    rw [Finset.sum_insert (by simp [before]), add_comm (dur (b j))]
    exact Nat.add_le_add_right (min_le_right _ _) _
  have hstep (j k : Job i) (h : b j < b k) : T (b j) + dur (b j) ≤ T (b k) := by
    apply le_min
    · refine le_trans (Nat.add_le_add_right (min_le_left _ _) _) ?_
      simpa only [batchCompletion, dur, add_assoc] using hs j k h
    · refine (hend j).trans (Finset.sum_le_sum_of_subset ?_)
      exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
        (Finset.mem_univ j), h⟩) (Finset.monotone_filter_right _ fun _ _ hl => hl.trans h)
  have hlt (j k : Job i) (h : b j < b k) : T (b j) < T (b k) := by
    have hpos : 0 < i.1.1 := hw.1
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left hpos _)) (hstep j k h)
  have heq (j k : Job i) : T (b j) = T (b k) ↔ b j = b k := by
    constructor
    · intro h
      exact le_antisymm (le_of_not_gt fun h' => (hlt k j h').ne h.symm)
        (le_of_not_gt fun h' => (hlt j k h').ne h)
    · exact congrArg T
  have hc (j : Job i) : completion i.1 (T ∘ b) id j = T (b j) + dur (b j) := by
    simp only [completion, batchCompletion, Function.comp_apply, id_eq, heq, dur, add_assoc]
  refine ⟨T ∘ b, ?_, ?_, ?_⟩
  · intro j k h
    change completion i.1 (T ∘ b) id j ≤ T (b k)
    rw [hc]
    apply hstep
    rcases lt_trichotomy (b j) (b k) with h' | h' | h'
    · exact h'
    · exact (ne_of_lt h ((heq j k).mpr h')).elim
    · exact (not_lt_of_ge (hlt k j h').le h).elim
  · refine le_trans (b := cost i b S) (Finset.sum_le_sum_of_subset ?_) hk
    intro j hj
    rw [Finset.mem_filter, hc] at hj
    refine Finset.mem_filter.mpr ⟨hj.1, hj.2.trans_le ?_⟩
    rw [completion, batchCompletion, add_assoc]
    exact Nat.add_le_add_right (min_le_left _ _) _
  · intro j
    rw [hc]
    exact (hend j).trans ((Finset.sum_le_sum_of_subset (Finset.insert_subset
      (Finset.mem_image_of_mem b (Finset.mem_univ j)) (Finset.filter_subset _ B))).trans htotal)

/-! ### The certificate in job order -/

-- Setup start, completion, due date, job data, processing contributions.
private abbrev Row := ℕ × ℕ × ℕ × (ℕ × ℕ) × List ℕ
private abbrev Cert := List Row × ℕ × List ℕ
private abbrev job (r : Row) := r.2.2.2.1
private abbrev date (r : Row) := r.2.2.1
private abbrev parts (r : Row) := r.2.2.2.2
private def charge (r : Row) := if date r < r.2.1 then (job r).2 else 0
private def part (r t : Row) := if t.1 = r.1 then (job t).1 else 0

private def Valid (s : ℕ) (rs : List Row) (r : Row) : Prop :=
  rs.map (part r) = parts r ∧ (r.1 :: s :: parts r).sum = r.2.1 ∧
    ∀ t ∈ rs, r.1 < t.1 → r.2.1 ≤ t.1

private def Accept (i : Inst) (c : Cert) : Prop :=
  0 < i.1.1 ∧ c.1.map job = i.1.2.1 ∧ c.1.map date = i.2 ∧
    (∀ r ∈ c.1, Valid i.1.1 c.1 r) ∧ c.1.map charge = c.2.2 ∧
    c.2.2.sum = c.2.1 ∧ c.2.1 ≤ i.1.2.2

private theorem charge_sum (i : Inst) (b : Job i → ℕ) (r : Job i → Row)
    (hj : ∀ j, job (r j) = i.1.2.1.get j) (hd : ∀ j, date (r j) = dueDate i j)
    (hc : ∀ j, (r j).2.1 = completion i.1 b id j) :
    ((List.ofFn r).map charge).sum = cost i b id := by
  rw [List.map_ofFn, List.sum_ofFn, cost, Finset.sum_filter]
  simp only [Function.comp_apply, charge, hj, hd, hc, weight]

private theorem sound {i : Inst} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ SerialBatchingWeightedLateJobsFeasible i := by
  obtain ⟨rs, total, ws⟩ := c
  obtain ⟨hs, hj, hd, hv, hw, ht, hk⟩ := h
  dsimp only at hj hd hv hw ht hk
  have hn : rs.length = numJobs i.1 := by simpa using congrArg List.length hj
  have hdlen : i.2.length = numJobs i.1 := by rw [← hd, List.length_map, hn]
  obtain ⟨r, rfl⟩ : ∃ r : Job i → Row, rs = List.ofFn r := by
    unfold Job
    rw [← hn]
    exact ⟨rs.get, (List.ofFn_get rs).symm⟩
  have hj' : ∀ j, job (r j) = i.1.2.1.get j := by
    rw [List.map_ofFn] at hj
    exact congrFun (List.ofFn_injective (hj.trans (List.ofFn_get _).symm))
  have hd' (j : Job i) : date (r j) = dueDate i j := by
    simp [dueDate, ← hd, List.map_ofFn, j.isLt]
  rw [List.forall_mem_ofFn_iff] at hv
  let b := fun j => (r j).1
  have hc (j : Job i) : (r j).2.1 = completion i.1 b id j := by
    rw [← (hv j).2.1, ← (hv j).1, List.map_ofFn, List.sum_cons, List.sum_cons,
      List.sum_ofFn, completion, batchCompletion, Finset.sum_filter]
    simp only [id_eq, Function.comp_apply, part, hj', b, proc, add_assoc]
  refine ⟨⟨hs, hdlen⟩, b, id, ?_, ?_⟩
  · intro j k hlt
    change completion i.1 b id j ≤ (r k).1
    rw [← hc]
    exact (hv j).2.2 (r k) (List.mem_ofFn.mpr ⟨k, rfl⟩) hlt
  · change cost i b id ≤ _
    rw [← charge_sum i b r hj' hd' hc, hw, ht]
    exact hk

private def row (i : Inst) (b : Job i → ℕ) (j : Job i) : Row :=
  (b j, completion i.1 b id j, dueDate i j, i.1.2.1.get j,
    List.ofFn fun k => if b k = b j then proc i.1 k else 0)

private def certificate (i : Inst) (b : Job i → ℕ) : Cert :=
  let rs := List.ofFn (row i b)
  (rs, cost i b id, rs.map charge)

private theorem complete {i : Inst} (hw : WellFormed i) {b : Job i → ℕ}
    (hs : IsBatchSchedule i.1 b id) (hk : cost i b id ≤ i.1.2.2) :
    Accept i (certificate i b) := by
  refine ⟨hw.1, ?_, ?_, ?_, rfl, charge_sum i b (row i b) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl), hk⟩
  · rw [certificate, List.map_ofFn]
    exact List.ofFn_get _
  · apply List.ext_getElem
    · simp [certificate, hw.2]
    · intro j hj hj'
      simp [certificate, row, date, dueDate, hj']
  · simp only [certificate, List.forall_mem_ofFn_iff]
    intro j
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_ofFn]
      rfl
    · simp only [row, parts, List.sum_cons, List.sum_ofFn, completion, batchCompletion,
        Finset.sum_filter, id_eq, add_assoc]
    · rw [List.forall_mem_ofFn_iff]
      exact fun k => hs j k

/-! ### Checks on decoded rows -/

-- The executable verifier uses the same predicate as the polynomial-time proof.
private def check (x w : List Bool) : Bool :=
  match bitDecode x, bitDecode w with
  | some i, some c => @decide (Accept i c) (by unfold Accept Valid; infer_instance)
  | _, _ => false

private def verify (q : List Bool × List Bool) :=
  (bitDecode (α := Inst) q.1).isSome && ((bitDecode (α := Cert) q.2).isSome && check q.1 q.2)

private theorem check_iff {x w : List Bool} {i : Inst} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : check x w = true ↔ Accept i c := by
  simp [check, hx, hw]

private theorem validPoly : Test fun z : (Inst × Cert) × Row =>
    Valid z.1.1.1.1 z.1.2.1 z.2 := by
  have h := Readable.input (Γ := (Inst × Cert) × Row)
  have rs := h.fst.snd.fst
  have r := h.snd
  simp only [Valid, ← List.forall₂_eq_eq_eq (α := ℕ), List.forall₂_map_left_iff,
    part, ite_eq_iff, List.sum_cons]
  refine Test.and (BusRouting.Reads.zip rs r.snd.snd.snd.snd ?_) (Test.and
    (Test.eq (r.fst.add (h.fst.fst.fst.fst.add r.snd.snd.snd.snd.sum)) r.snd.fst)
    (Test.all rs ?_))
  · have t := (Readable.input (Γ := ((Inst × Cert) × Row) × Row × ℕ)).snd
    have e := Test.eq t.fst.fst (Readable.input.fst.snd.fst)
    exact (e.and (Test.eq t.fst.snd.snd.snd.fst.fst t.snd)).or
      (e.not.and (Test.eq (.const 0) t.snd))
  · exact (Test.lt r.fst.lift Readable.input.snd.fst).imp
      (Test.le r.snd.fst.lift Readable.input.snd.fst)

private theorem acceptPoly : Test fun z : Inst × Cert => Accept z.1 z.2 := by
  have h := Readable.input (Γ := Inst × Cert)
  have rs := h.snd.fst
  have ws := h.snd.snd.snd
  have total := h.snd.snd.fst
  simp only [Accept, ← List.forall₂_eq_eq_eq (α := ℕ × ℕ), ← List.forall₂_eq_eq_eq (α := ℕ),
    List.forall₂_map_left_iff, charge, ite_eq_iff]
  refine Test.and (Test.lt (.const 0) h.fst.fst.fst) (Test.and
    (BusRouting.Reads.zip rs h.fst.fst.snd.fst ?_) (Test.and
      (BusRouting.Reads.zip rs h.fst.snd ?_) (Test.and (Test.all rs validPoly) (Test.and
        (BusRouting.Reads.zip rs ws ?_) ((Test.eq ws.sum total).and
          (Test.le total h.fst.fst.snd.snd))))))
  · have t := (Readable.input (Γ := (Inst × Cert) × Row × ℕ × ℕ)).snd
    have j := t.fst.snd.snd.snd.fst
    simp only [Prod.ext_iff]
    exact (Test.eq j.fst t.snd.fst).and (Test.eq j.snd t.snd.snd)
  · exact Test.eq Readable.input.snd.fst.snd.snd.fst Readable.input.snd.snd
  · have t := (Readable.input (Γ := (Inst × Cert) × Row × ℕ)).snd
    have late := Test.lt t.fst.snd.snd.fst t.fst.snd.fst
    exact (late.and (Test.eq t.fst.snd.snd.snd.fst.snd t.snd)).or
      (late.not.and (Test.eq (.const 0) t.snd))

/-! ### Bit length of the certificate -/

private theorem horizon_size {i : Inst} {n : ℕ} (hn : numJobs i.1 ≤ n)
    (hs : i.1.1.size ≤ n + 1) (hp : ∀ j, (proc i.1 j).size ≤ n + 1) :
    (horizon i).size ≤ 2 * n + 2 := by
  have hsum : ∑ j, proc i.1 j ≤ numJobs i.1 * 2 ^ (n + 1) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (Nat.size_le.mp (hp j)).le)
  have hprod : numJobs i.1 * 2 ^ (n + 1) < 2 ^ n * 2 ^ (n + 1) :=
    Nat.mul_lt_mul_of_pos_right (hn.trans_lt Nat.lt_two_pow_self) (by positivity)
  apply Nat.size_le.mpr
  rw [show 2 * n + 2 = n + (n + 1) + 1 by omega, pow_succ, pow_add]
  unfold horizon
  have := Nat.mul_le_mul_left (numJobs i.1) (Nat.size_le.mp hs).le
  omega

private theorem short {x : List Bool} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    {b : Job i → ℕ} (hk : cost i b id ≤ i.1.2.2)
    (hc : ∀ j, completion i.1 b id j ≤ horizon i) :
    (bitEncode (certificate i b)).length ≤ 100 * (x.length + 1) ^ 3 := by
  have hn : numJobs i.1 ≤ x.length := hw.2 ▸ decoded_snd_list_length_le hx
  obtain ⟨h₁, hd⟩ := decode_pair_fields hx
  obtain ⟨hs, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hj, hK⟩ := decode_pair_fields h₂
  have := length_frames x
  have := length_frames (firstFrame x)
  have := length_frames (afterFrame (firstFrame x))
  have hs' := size_decodeNat_le (firstFrame (firstFrame x))
  have hK' := size_decodeNat_le (afterFrame (afterFrame (firstFrame x)))
  rw [Option.some.inj hs] at hs'
  rw [Option.some.inj hK] at hK'
  have h (j : Job i) : (proc i.1 j).size ≤ x.length + 1 ∧ (weight i.1 j).size ≤ x.length + 1 ∧
      (dueDate i j).size ≤ x.length + 1 := by
    have hpw := sum_le_of_decode (fun a : ℕ × ℕ => a.1.size + a.2.size - 1) (by
      rintro p ⟨a, b⟩ h
      apply Nat.sub_le_iff_le_add.mpr
      simpa only [BinaryNatEncoding.length_encodeNat] using NatPair.decoded_payload_length_le h) hj
    have hm := (List.le_sum_of_mem (List.mem_map_of_mem (i.1.2.1.get_mem j))).trans hpw
    have hd' := sum_le_of_decode (fun a : ℕ => a.size - 1)
      (fun p a h => Nat.sub_le_iff_le_add.mpr (Option.some.inj h ▸ size_decodeNat_le p)) hd
    have hjd : j.val < i.2.length := hw.2.symm ▸ j.isLt
    have hdm := (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hjd))).trans hd'
    simp only [proc, weight, dueDate, List.getD_eq_getElem _ _ hjd]
    omega
  let n := x.length
  let m := n * (2 * (n + 1) + 1)
  let rs := List.ofFn (row i b)
  have hh := horizon_size hn (hs'.trans (by omega)) (fun j => (h j).1)
  have hrows : (bitEncode rs).length ≤ n * (2 * (m + 16 * n + 22) + 1) := by
    refine (length_bitEncode_list_le (l := rs) (m := m + 16 * n + 22) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [rs] using hn))
    rw [List.forall_mem_ofFn_iff]
    intro j
    have hstart : b j ≤ completion i.1 b id j := by
      unfold completion batchCompletion
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have h₁ := (Nat.size_le_size hstart).trans ((Nat.size_le_size (hc j)).trans hh)
    have h₂ := (Nat.size_le_size (hc j)).trans hh
    have h₃ : (bitEncode (List.ofFn fun k => if b k = b j then proc i.1 k else 0)).length ≤ m := by
      refine (list_nat_encode_length_le _ (n + 1) ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hn))
      rw [List.forall_mem_ofFn_iff]
      intro k
      split
      · exact (h k).1
      · simp
    obtain ⟨hp, hv, hd⟩ := h j
    simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    unfold proc at hp
    unfold weight at hv
    unfold n
    omega
  have hws : (bitEncode (rs.map charge)).length ≤ m := by
    refine (list_nat_encode_length_le _ (n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [rs] using hn))
    rw [List.map_ofFn, List.forall_mem_ofFn_iff]
    intro j
    simp only [Function.comp_apply, charge]
    split
    · exact (h j).2.1
    · simp
  have ht := (Nat.size_le_size hk).trans hK'
  change (bitEncode (rs, cost i b id, rs.map charge)).length ≤ _
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  calc
    _ ≤ 2 * (n * (2 * (m + 16 * n + 22) + 1)) + 1 + (2 * (n + 1) + 1 + m) := by omega
    _ ≤ _ := by
      unfold m n
      nlinarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3)]

/-- **SERIAL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|s-batch|∑ w_i U_i`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem serialBatchingWeightedLateJobs_mem_NP :
    serialBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have hi : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_prod n (polyDecodable_prod (polyDecodable_list pair) n)) (polyDecodable_list n)
  have hr : PolyDecodable Row := polyDecodable_prod n (polyDecodable_prod n
    (polyDecodable_prod n (polyDecodable_prod pair (polyDecodable_list n))))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hr)
    (polyDecodable_prod n (polyDecodable_list n))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ SerialBatchingWeightedLateJobsFeasible i) (check := Accept)
    hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) (fun x => ?_) acceptPoly
    (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [serialBatchingWeightedLateJobsDec, hx]
  · obtain ⟨b, hs, hk, hb⟩ := bounded_schedule h.1 h.2
    exact ⟨certificate i b, complete h.1 hs hk, by simpa using short hx h.1 hk hb⟩

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-server scheduling with unit setups and a total completion bound belongs to NP

The certificate lists, in input order, the machine, setup start, processing start, completion
and running total of completion times for each job. The verifier checks the additions on adjacent
rows and compares every pair of rows. Since even a zero-duration job has a positive completion
time, the running totals distinguish positions: a pair with equal totals is a diagonal pair.
Neither machine numbers nor times need to be enumerated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open ResourceConstrainedScheduling (size_decodeNat_le)
open DecodedInputTests

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev start (r : Row) := r.2.1
private abbrev processing (r : Row) := r.2.2.1
private abbrev finish (r : Row) := r.2.2.2.1
private abbrev total (r : Row) := r.2.2.2.2

private def jobOK (m K p : ℕ) (r : Row) : Bool :=
  decide (r.1 < m) && decide (start r + 1 = processing r) &&
    decide (processing r + p = finish r) && !decide (K < total r)

private def compatible (a b : Row) : Bool :=
  decide (total a = total b) ||
    (!decide (start a = start b) &&
      (!decide (a.1 = b.1) || !decide (start b < finish a) || !decide (start a < finish b)))

private def totalsOK (s : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => decide (s + finish r = total r) && totalsOK (total r) rs

private def check (i : SingleServerUnitSetupTotalCompletionInstance) (rs : List Row) : Bool :=
  decide (0 < i.1) && (decide (i.2.1.length = rs.length) &&
    (i.2.1.zip rs).all fun q => jobOK i.1 i.2.2 q.1 q.2) &&
    totalsOK 0 rs && rs.all fun a => rs.all (compatible a)

private def subtotal {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :=
  ∑ k, if k ≤ j then c k else 0

private theorem totalsOK_iff {n : ℕ} (f : Fin n → Row) (s : ℕ) :
    totalsOK s (List.ofFn f) = true ↔ ∀ j, total (f j) = s + subtotal (finish ∘ f) j := by
  induction n generalizing s with
  | zero => simp [totalsOK]
  | succ n ih =>
    rw [List.ofFn_succ, totalsOK, Bool.and_eq_true, decide_eq_true_eq, ih, Fin.forall_fin_succ]
    have hz : subtotal (finish ∘ f) 0 = finish (f 0) := by
      simp [subtotal]
    have hs (j : Fin n) : subtotal (finish ∘ f) j.succ =
        finish (f 0) + subtotal (finish ∘ fun k : Fin n => f k.succ) j := by
      simp [subtotal, Fin.sum_univ_succ]
    rw [hz]
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨h.symm, fun j => by rw [hs, ← Nat.add_assoc, h]; exact ht j⟩
    · rintro ⟨h, ht⟩
      exact ⟨h.symm, fun j => by rw [h, Nat.add_assoc, ← hs]; exact ht j⟩

private theorem check_ofFn {i : SingleServerUnitSetupTotalCompletionInstance}
    (f : Fin i.2.1.length → Row) :
    check i (List.ofFn f) = true ↔ WellFormed i ∧
      (∀ j, (f j).1 < i.1 ∧ start (f j) + 1 = processing (f j) ∧
        processing (f j) + i.2.1.get j = finish (f j) ∧ total (f j) ≤ i.2.2) ∧
      (∀ j, total (f j) = subtotal (finish ∘ f) j) ∧
      ∀ j k, total (f j) = total (f k) ∨ (start (f j) ≠ start (f k) ∧
        ((f j).1 ≠ (f k).1 ∨ finish (f j) ≤ start (f k) ∨ finish (f k) ≤ start (f j))) := by
  have hz : i.2.1.zip (List.ofFn f) = List.ofFn fun j => (i.2.1.get j, f j) := by
    apply List.ext_getElem <;> simp
  simp only [check, hz, List.length_ofFn, Bool.and_eq_true, totalsOK_iff, Nat.zero_add,
    List.all_eq_true, List.mem_ofFn, forall_exists_index]
  simp [WellFormed, jobOK, compatible, and_assoc, or_assoc, not_lt]

private theorem subtotal_strictMono {n : ℕ} {c : Fin n → ℕ} (hc : ∀ j, 0 < c j) :
    StrictMono (subtotal c) := by
  intro j k hjk
  apply Finset.sum_lt_sum
  · intro l _
    by_cases hl : l ≤ j
    · simp [hl, hl.trans hjk.le]
    · simp [hl]
  · exact ⟨k, Finset.mem_univ _, by simp [not_le.mpr hjk, hc]⟩

private theorem sum_le_of_subtotals {n K : ℕ} (c : Fin n → ℕ)
    (h : ∀ j, subtotal c j ≤ K) : ∑ j, c j ≤ K := by
  cases n with
  | zero => simp
  | succ n => simpa [subtotal, Fin.le_last] using h (Fin.last n)

private theorem check_sound {i : SingleServerUnitSetupTotalCompletionInstance} {rs : List Row}
    (h : check i rs = true) : WellFormed i ∧ SingleServerUnitSetupTotalCompletionFeasible i := by
  have hl : rs.length = i.2.1.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.1.symm
  let f := fun j : Fin i.2.1.length => rs.get (j.cast hl.symm)
  rw [← List.ofFn_get rs, List.ofFn_congr hl, check_ofFn] at h
  obtain ⟨hw, hj, ht, hp⟩ := h
  have hfinish (j) : start (f j) + 1 + i.2.1.get j = finish (f j) := by
    rw [(hj j).2.1, (hj j).2.2.1]
  have hm : StrictMono (subtotal (finish ∘ f)) := by
    apply subtotal_strictMono
    intro j
    rw [Function.comp_apply, ← hfinish]
    omega
  have hpair (j k) (hne : j ≠ k) := (hp j k).resolve_left fun he =>
    hne (hm.injective ((ht j).symm.trans (he.trans (ht k))))
  refine ⟨hw, fun j => ⟨(f j).1, (hj j).1⟩, start ∘ f, fun j k hne => (hpair j k hne).1,
    fun j k hne he => ?_, ?_⟩
  · simp only [Function.comp_apply, hfinish]
    exact (hpair j k hne).2.resolve_left (not_not.mpr (congrArg Fin.val he))
  · simp only [Function.comp_apply, hfinish]
    exact sum_le_of_subtotals (finish ∘ f) fun j => (ht j).symm ▸ (hj j).2.2.2

private theorem check_complete {i : SingleServerUnitSetupTotalCompletionInstance}
    (hw : WellFormed i) (hs : SingleServerUnitSetupTotalCompletionFeasible i) :
    ∃ f : Fin i.2.1.length → Row, check i (List.ofFn f) = true := by
  obtain ⟨μ, t, hserver, hmachine, hsum⟩ := hs
  let c := fun j => t j + 1 + i.2.1.get j
  let f : Fin i.2.1.length → Row := fun j => (μ j, t j, t j + 1, c j, subtotal c j)
  refine ⟨f, (check_ofFn f).2 ⟨hw, fun j => ⟨(μ j).isLt, rfl, rfl, ?_⟩,
    fun _ => rfl, fun j k => ?_⟩⟩
  · change subtotal c j ≤ i.2.2
    refine le_trans ?_ hsum
    unfold subtotal
    exact Finset.sum_le_sum fun l _ => by split <;> simp [c]
  · by_cases h : j = k
    · exact Or.inl (by rw [h])
    refine Or.inr ⟨hserver j k h, ?_⟩
    exact or_iff_not_imp_left.mpr fun he => hmachine j k h (Fin.ext (not_not.mp he))

/-! ### Polynomial-time checks on decoded rows -/

-- Executable form of the check for examples on encoded inputs.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := SingleServerUnitSetupTotalCompletionInstance) q.1,
      bitDecode (α := List Row) q.2 with
  | some i, some rs => check i rs
  | _, _ => false

private abbrev Input := SingleServerUnitSetupTotalCompletionInstance × List Row

-- Zip with a one-row shift, starting with total zero. The zip ends at the last real row.
private theorem totalsPoly : Checks (fun z : Input => totalsOK 0 z.2 = true) := by
  let first : Row := (0, 0, 0, 0, 0)
  have steps (a : Row) (rs : List Row) : totalsOK (total a) rs = true ↔
      ∀ p ∈ (a :: rs).zip rs, total p.1 + finish p.2 = total p.2 := by
    induction rs generalizing a with
    | nil => simp [totalsOK]
    | cons r rs ih => simp [totalsOK, ih]
  have pairs : Reads (fun z : Input => (first :: z.2).zip z.2) := by
    have hn := polyCanonical_nat
    have hr : PolyCanonical Row := polyCanonical_prod hn (polyCanonical_prod hn
      (polyCanonical_prod hn (polyCanonical_prod hn hn)))
    obtain ⟨C, hC, hc⟩ := polyCanonical_list hr
    have hz : PolyRaw (fun rs : List Row => (first :: rs).zip rs) :=
      (((PolyRaw.const first).cons PolyRaw.id).pair PolyRaw.id).comp PolyRaw.zip
    obtain ⟨Z, hZ, he⟩ := hz
    refine ⟨_, (polyAfterFrame.comp hC).comp hZ, fun hx => ?_⟩
    simp only [Function.comp_apply, hc _ _ (decode_pair_fields hx).2, he, bitDecode_bitEncode]
  change Checks (fun z : Input => totalsOK (total first) z.2 = true)
  simp only [steps]
  apply Checks.all pairs
  have p := (Reads.self (α := Input × Row × Row)).snd
  exact Checks.eq (Decoded.Readable.add p.fst.snd.snd.snd.snd p.snd.snd.snd.snd.fst)
    p.snd.snd.snd.snd.snd

private theorem checkPoly : Checks (fun z : Input => check z.1 z.2 = true) := by
  have h := Reads.self (α := Input)
  have jobs : Checks (fun z : Input =>
      List.Forall₂ (fun p r => jobOK z.1.1 z.1.2.2 p r = true) z.1.2.1 z.2) := by
    apply BusRouting.Reads.zip h.fst.snd.fst h.snd
    simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    have p := (Reads.self (α := Input × ℕ × Row)).snd.fst
    have r := (Reads.self (α := Input × ℕ × Row)).snd.snd
    exact (((Checks.lt r.fst h.fst.fst.lift).and
      (Checks.eq (Decoded.Readable.add r.snd.fst (Reads.const 1)) r.snd.snd.fst)).and
      (Checks.eq (Decoded.Readable.add r.snd.snd.fst p) r.snd.snd.snd.fst)).and
      (Checks.lt h.fst.snd.snd.lift r.snd.snd.snd.snd).not
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine Checks.and (Checks.and (Checks.and (Checks.lt (Reads.const 0) h.fst.fst) ?_) totalsPoly) ?_
  · simpa only [List.forall₂_iff_zip, Prod.forall] using jobs
  · apply Checks.all h.snd
    apply Checks.all h.snd.lift
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    have a := (Reads.self (α := (Input × Row) × Row)).fst.snd
    have b := (Reads.self (α := (Input × Row) × Row)).snd
    apply Checks.or (Checks.eq a.snd.snd.snd.snd b.snd.snd.snd.snd)
    apply Checks.and (Checks.eq a.snd.fst b.snd.fst).not
    exact ((Checks.eq a.fst b.fst).not.or (Checks.lt b.snd.fst a.snd.snd.snd.fst).not).or
      (Checks.lt a.snd.fst b.snd.snd.snd.fst).not

/-! ### Certificate length and membership -/

private theorem certificate_length {x : List Bool}
    {i : SingleServerUnitSetupTotalCompletionInstance} (hx : bitDecode x = some i)
    {f : Fin i.2.1.length → Row}
    (h : check i (List.ofFn f) = true) :
    (bitEncode (List.ofFn f)).length ≤ x.length * (18 * (x.length + 1) + 9) := by
  have hn := decoded_middle_list_length_le hx
  have sizes : i.1.size ≤ x.length + 1 ∧ i.2.2.size ≤ x.length + 1 := by
    obtain ⟨m, ps, K⟩ := i
    obtain ⟨a, y, rfl, ha, hy⟩ := decoded_pair_parts hx
    obtain ⟨p, b, rfl, _, hb⟩ := decoded_pair_parts hy
    have h₁ := size_decodeNat_le a
    have h₂ := size_decodeNat_le b
    rw [Option.some.inj ha] at h₁
    rw [Option.some.inj hb] at h₂
    simp only [List.length_append, length_delimit]
    omega
  refine (length_bitEncode_list_le (l := List.ofFn f) (m := 9 * (x.length + 1) + 4) ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  intro r hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨_, hj, hu, _⟩ := (check_ofFn f).mp h
  obtain ⟨hm, ht, hc, hK⟩ := hj j
  have hle : finish (f j) ≤ total (f j) := by
    rw [hu, subtotal]
    have hsingle := Finset.single_le_sum (f := fun k => if k ≤ j then finish (f k) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simpa using hsingle
  have hsize {v : ℕ} (hv : v ≤ i.2.2) := (Nat.size_le_size hv).trans sizes.2
  have h₁ := (Nat.size_le_size hm.le).trans sizes.1
  have h₂ := hsize (v := start (f j)) (by omega)
  have h₃ := hsize (v := processing (f j)) (by omega)
  have h₄ := hsize (hle.trans hK)
  have h₅ := hsize hK
  dsimp only [start, processing, finish, total] at h₂ h₃ h₄ h₅
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time
(`P;S1|s_i=1|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerUnitSetupTotalCompletion_mem_NP :
    singleServerUnitSetupTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hi := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn) hn)
  have hr : PolyDecodable Row := polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ SingleServerUnitSetupTotalCompletionFeasible i)
    (check := fun i rs => check i rs = true) hi (polyDecodable_list hr)
    (Polynomial.X * (Polynomial.C 18 * (Polynomial.X + 1) + Polynomial.C 9))
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := SingleServerUnitSetupTotalCompletionInstance) x <;>
      simp [singleServerUnitSetupTotalCompletionDec, hx]
  · obtain ⟨f, hf⟩ := check_complete hg.1 hg.2
    exact ⟨List.ofFn f, hf, by simpa using certificate_length hx hf⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# TWO-STAGE HYBRID FLOW SHOP belongs to NP

The verifier reads one row per job, in input order, with a positive tag, a machine number
and the two occupied intervals. Tags increase strictly: a lockstep scan of the certificate
against a shifted copy checks this. Thus the all-pairs scan can skip exactly the diagonal,
even when several jobs have identical processing times. The decoded arithmetic checks
compare each binary finish time with the sum of the start time and processing time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Decoded FrameLoop
open Cslib.Complexity.PolyTimeKit

/-- `((tag, machine), (start₁, finish₁), (start₂, finish₂))`. -/
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def fits (d : ℕ) (job : ℕ × ℕ) (r : Row) : Bool :=
  decide (0 < job.1) && decide (0 < job.2) && decide (0 < r.1.1) && decide (r.1.2 < 2) &&
  decide (r.2.1.1 + job.1 = r.2.1.2) && decide (r.2.2.1 + job.2 = r.2.2.2) &&
  !decide (r.2.2.1 < r.2.1.2) && !decide (d < r.2.2.2)

private def apart (p q : ℕ × ℕ) : Bool := !decide (q.1 < p.2) || !decide (p.1 < q.2)

private def compatible (p q : Row) : Bool :=
  decide (p.1.1 = q.1.1) || ((!decide (p.1.2 = q.1.2) || apart p.2.1 q.2.1) &&
    apart p.2.2 q.2.2)

private theorem fits_iff (d : ℕ) (job : ℕ × ℕ) (r : Row) : fits d job r = true ↔
    (0 < job.1 ∧ 0 < job.2) ∧ 0 < r.1.1 ∧ r.1.2 < 2 ∧
    (r.2.1.1 + job.1 = r.2.1.2 ∧ r.2.2.1 + job.2 = r.2.2.2) ∧
    r.2.1.2 ≤ r.2.2.1 ∧ r.2.2.2 ≤ d := by
  simp [fits, and_assoc]

private theorem compatible_iff (p q : Row) : compatible p q = true ↔
    p.1.1 = q.1.1 ∨ ((p.1.2 = q.1.2 → p.2.1.2 ≤ q.2.1.1 ∨ q.2.1.2 ≤ p.2.1.1) ∧
      (p.2.2.2 ≤ q.2.2.1 ∨ q.2.2.2 ≤ p.2.2.1)) := by
  simp [compatible, apart, or_iff_not_imp_left]

private def boundary : Row := ((0, 0), (0, 0), (0, 0))

private def step (p q : Row) : Bool := decide (q.1.1 = 0) || decide (p.1.1 < q.1.1)

private def check (i : TwoStageHybridFlowShopInstance) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && (i.1.zip rs).all (fun z => fits i.2 z.1 z.2) &&
    ((boundary :: rs).zip (rs ++ [boundary])).all (fun z => step z.1 z.2) &&
    rs.all fun p => rs.all (compatible p)

private theorem ordered (p : Row) (rs : List Row) (h : ∀ r ∈ rs, 0 < r.1.1) :
    ((p :: rs).zip (rs ++ [boundary])).all (fun z => step z.1 z.2) = true ↔
      (p :: rs).Pairwise (fun a b => a.1.1 < b.1.1) := by
  let : Trans (fun a b : Row => a.1.1 < b.1.1) (fun a b : Row => a.1.1 < b.1.1)
      (fun a b : Row => a.1.1 < b.1.1) := ⟨fun hab hbc => lt_trans hab hbc⟩
  rw [← List.isChain_iff_pairwise]
  induction rs generalizing p with
  | nil => simp [step, boundary]
  | cons r rs ih =>
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      List.isChain_cons_cons]
    refine and_congr ?_ (ih r (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    simp [step, (h r List.mem_cons_self).ne']

private theorem check_sound {i : TwoStageHybridFlowShopInstance} {rs : List Row}
    (h : check i rs = true) : WellFormed i ∧ TwoStageHybridFlowShopFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hf⟩, hs⟩, hc⟩ := h
  let r (j : Fin i.1.length) := rs[j.val]'(by omega)
  have hf' (j : Fin i.1.length) : fits i.2 (i.1.get j) (r j) = true := by
    have hj : j.val < (i.1.zip rs).length := by simp [hlen, show j.val < rs.length by omega]
    have := List.all_eq_true.mp hf _ (List.getElem_mem hj)
    rwa [List.getElem_zip] at this
  simp only [fits_iff] at hf'
  have pos : ∀ a ∈ rs, 0 < a.1.1 := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact (hf' ⟨j, by omega⟩).2.1
  have hp := (List.pairwise_cons.mp ((ordered boundary rs pos).mp hs)).2
  have strict (j k : Fin i.1.length) (hjk : j < k) : (r j).1.1 < (r k).1.1 :=
    List.pairwise_iff_getElem.mp hp j.val k.val (by omega) (by omega) hjk
  have pair (j k : Fin i.1.length) (hne : j ≠ k) :
      ((r j).1.2 = (r k).1.2 → (r j).2.1.2 ≤ (r k).2.1.1 ∨ (r k).2.1.2 ≤ (r j).2.1.1) ∧
      ((r j).2.2.2 ≤ (r k).2.2.1 ∨ (r k).2.2.2 ≤ (r j).2.2.1) := by
    have htag : (r j).1.1 ≠ (r k).1.1 := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact (strict j k hl).ne
      · exact (strict k j hl).ne'
    have mem (l : Fin i.1.length) : r l ∈ rs := List.getElem_mem _
    have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ (mem j)) _ (mem k)
    exact ((compatible_iff _ _).mp ht).resolve_left htag
  constructor
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact (hf' j).1
  · have ends (j : Fin i.1.length) := (hf' j).2.2.2.1
    refine ⟨fun j => ⟨(r j).1.2, (hf' j).2.2.1⟩, fun j => (r j).2.1.1,
      fun j => (r j).2.2.1, ?_, ?_, ?_, ?_⟩
    · intro j k hjk hm
      rw [(ends j).1, (ends k).1]
      exact (pair j k hjk).1 (congrArg Fin.val hm)
    · intro j k hjk
      rw [(ends j).2, (ends k).2]
      exact (pair j k hjk).2
    · intro j
      rw [(ends j).1]
      exact (hf' j).2.2.2.2.1
    · intro j
      rw [(ends j).2]
      exact (hf' j).2.2.2.2.2

private def entry (i : TwoStageHybridFlowShopInstance) (μ : Fin i.1.length → Fin 2)
    (s t : Fin i.1.length → ℕ) (j : Fin i.1.length) : Row :=
  ((j.val + 1, (μ j).val), (s j, s j + (i.1.get j).1), (t j, t j + (i.1.get j).2))

private theorem check_complete {i : TwoStageHybridFlowShopInstance} (hw : WellFormed i)
    {μ : Fin i.1.length → Fin 2} {s t : Fin i.1.length → ℕ}
    (h₁ : ∀ j k, j ≠ k → μ j = μ k →
      s j + (i.1.get j).1 ≤ s k ∨ s k + (i.1.get k).1 ≤ s j)
    (h₂ : ∀ j k, j ≠ k → t j + (i.1.get j).2 ≤ t k ∨ t k + (i.1.get k).2 ≤ t j)
    (hf : ∀ j, s j + (i.1.get j).1 ≤ t j) (hd : ∀ j, t j + (i.1.get j).2 ≤ i.2) :
    check i (List.ofFn (entry i μ s t)) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨List.length_ofFn.symm, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
    have hn' : n < i.1.length := by simpa using hn
    let j : Fin i.1.length := ⟨n, hn'⟩
    rw [List.getElem_zip, List.getElem_ofFn]
    change fits i.2 (i.1.get j) (entry i μ s t j) = true
    exact (fits_iff _ _ _).mpr ⟨hw _ (i.1.get_mem j), Nat.succ_pos _, (μ j).isLt,
      ⟨rfl, rfl⟩, hf j, hd j⟩
  · have pos : ∀ r ∈ List.ofFn (entry i μ s t), 0 < r.1.1 := by
      intro r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact Nat.succ_pos _
    apply (ordered _ _ pos).mpr
    exact List.pairwise_cons.mpr ⟨pos, List.pairwise_ofFn.mpr fun _ _ hjk => Nat.succ_lt_succ hjk⟩
  · simp only [List.all_eq_true]
    intro p hp q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    apply (compatible_iff _ _).mpr
    by_cases he : j = k
    · exact Or.inl (by rw [he])
    · exact Or.inr ⟨fun hm => h₁ j k he (Fin.ext hm), h₂ j k he⟩

/-! ### Polynomial-time checks on decoded rows -/

-- Executable form of the decoded check for bit-string examples.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some rs => check i rs
  | _, _ => false

private theorem verify_eq {x w : List Bool} {i : TwoStageHybridFlowShopInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = check i rs := by
  simp [verify, hx, hw]

private theorem checkPoly : DecodedInputTests.Checks
    (fun z : TwoStageHybridFlowShopInstance × List Row => check z.1 z.2 = true) := by
  have h : Readable (fun z : TwoStageHybridFlowShopInstance × List Row => z) := .input
  have jobs : Test (fun z : TwoStageHybridFlowShopInstance × List Row =>
      List.Forall₂ (fun j r => fits z.1.2 j r = true) z.1.1 z.2) := by
    apply BusRouting.Reads.zip h.fst.fst h.snd
    simp only [fits_iff]
    have row : Readable (fun z : (TwoStageHybridFlowShopInstance × List Row) ×
        (ℕ × ℕ) × Row => z.2.2) := Readable.input.snd.snd
    have job : Readable (fun z : (TwoStageHybridFlowShopInstance × List Row) ×
        (ℕ × ℕ) × Row => z.2.1) := Readable.input.snd.fst
    have a := row.snd.fst
    have b := row.snd.snd
    apply Test.and ((Test.lt (.const 0) job.fst).and (Test.lt (.const 0) job.snd))
    apply Test.and (Test.lt (.const 0) row.fst.fst)
    apply Test.and (Test.lt row.fst.snd (.const 2))
    exact ((Test.eq (a.fst.add job.fst) a.snd).and (Test.eq (b.fst.add job.snd) b.snd)).and
      ((Test.le a.snd b.fst).and (Test.le b.snd h.fst.snd.lift))
  have adjacent : Test (fun z : TwoStageHybridFlowShopInstance × List Row =>
      List.Forall₂ (fun p q => step p q = true) (boundary :: z.2) (z.2 ++ [boundary])) := by
    apply BusRouting.Reads.zip (BusRouting.Reads.cons (BusRouting.fixed boundary) h.snd)
      (BusRouting.Reads.snoc h.snd (BusRouting.fixed boundary))
    simp only [step, Bool.or_eq_true, decide_eq_true_eq]
    exact Test.or (Test.eq Readable.input.snd.snd.fst.fst (.const 0))
      (Test.lt Readable.input.snd.fst.fst.fst Readable.input.snd.snd.fst.fst)
  have pairs : Test (fun z : TwoStageHybridFlowShopInstance × List Row =>
      ∀ p ∈ z.2, ∀ q ∈ z.2, compatible p q = true) := by
    apply Test.all h.snd
    apply Test.all h.snd.lift
    simp only [compatible_iff]
    have pq : Readable (fun z : ((TwoStageHybridFlowShopInstance × List Row) × Row) × Row => z) :=
      .input
    have p := pq.fst.snd
    have q := pq.snd
    apply Test.or (Test.eq p.fst.fst q.fst.fst)
    apply Test.and
    · apply Test.imp (Test.eq p.fst.snd q.fst.snd)
      exact (Test.le p.snd.fst.snd q.snd.fst.fst).or (Test.le q.snd.fst.snd p.snd.fst.fst)
    · exact (Test.le p.snd.snd.snd q.snd.snd.fst).or (Test.le q.snd.snd.snd p.snd.snd.fst)
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip, List.length_cons, List.length_append, List.length_nil,
    true_and, eq_self] using! (jobs.and adjacent).and pairs

/-! ### Certificate size -/

private theorem certificate_length {x : List Bool} {i : TwoStageHybridFlowShopInstance}
    (hx : bitDecode x = some i) (μ : Fin i.1.length → Fin 2) {s t : Fin i.1.length → ℕ}
    (hf : ∀ j, s j + (i.1.get j).1 ≤ t j) (hd : ∀ j, t j + (i.1.get j).2 ≤ i.2) :
    (bitEncode (List.ofFn (entry i μ s t))).length ≤ x.length * (30 * (x.length + 1) + 15) := by
  let m := x.length + 1
  have hn := decoded_fst_list_length_le hx
  have hdsize : i.2.size ≤ m := by
    obtain ⟨u, v, he, -, hv⟩ := decoded_pair_parts hx
    have hval : decodeNat v = i.2 := Option.some.inj hv
    rw [← hval, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le v).trans
    simp [m, he]
  have time {a : ℕ} (ha : a ≤ i.2) : a.size ≤ m := (Nat.size_le_size ha).trans hdsize
  have short (r : Row) (hr : r ∈ List.ofFn (entry i μ s t)) :
      (bitEncode r).length ≤ 15 * m + 7 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have htag := size_le_self (j.val + 1)
    have hm := size_le_self (μ j).val
    have h₁ := time ((hf j).trans (Nat.le_add_right _ _ |>.trans (hd j)))
    have h₂ := time (hd j)
    have hs := time ((Nat.le_add_right _ _).trans ((hf j).trans
      ((Nat.le_add_right _ _).trans (hd j))))
    have ht := time ((Nat.le_add_right _ _).trans (hd j))
    simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    unfold m at *
    omega
  have bound := length_bitEncode_list_le short
  rw [List.length_ofFn] at bound
  exact bound.trans (Nat.mul_le_mul hn (by unfold m; omega))

/-- **TWO-STAGE HYBRID FLOW SHOP belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoStageHybridFlowShop_mem_NP :
    twoStageHybridFlowShopDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TwoStageHybridFlowShopFeasible i)
    (check := fun i rs => check i rs = true) (polyDecodable_prod (polyDecodable_list hp) hn)
    (polyDecodable_list (polyDecodable_prod hp (polyDecodable_prod hp hp)))
    (Polynomial.X * (Polynomial.C 30 * (Polynomial.X + 1) + Polynomial.C 15))
    (fun x => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := TwoStageHybridFlowShopInstance) x <;>
      simp [twoStageHybridFlowShopDec, hx]
  · rintro x i hx ⟨hw, μ, s, t, h₁, h₂, hf, hd⟩
    exact ⟨List.ofFn (entry i μ s t), check_complete hw h₁ h₂ hf hd,
      by simpa using certificate_length hx μ hf hd⟩

end MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

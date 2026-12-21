/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# TWO-STAGE HYBRID FLOW SHOP belongs to NP

The verifier reads one row per job, in input order, with a positive tag, a machine number
and the two occupied intervals. Tags increase strictly: a lockstep scan of the certificate
against a shifted copy checks this. Thus the all-pairs scan can skip exactly the diagonal,
even when several jobs have identical processing times. Endpoints are binary, and checking
each interval's length uses the SUBSET-SUM verifier with both summands selected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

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

/-! ### From decoded rows to bit strings -/

private def readPair (x : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readRow (x : List Bool) : Row :=
  (readPair (firstFrame x), readPair (firstFrame (afterFrame x)),
    readPair (afterFrame (afterFrame x)))

private theorem readPair_eq {x : List Bool} {p : ℕ × ℕ} (h : bitDecode x = some p) :
    readPair x = p := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem readRow_eq {x : List Bool} {r : Row} (h : bitDecode x = some r) :
    readRow x = r := by
  obtain ⟨ha, hbc⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  exact Prod.ext (readPair_eq ha) (Prod.ext (readPair_eq hb) (readPair_eq hc))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TwoStageHybridFlowShopInstance) q.1).isSome &&
  (bitDecode (α := List Row) q.2).isSome &&
  all2 (fun d j r => fits (decodeNat d) (readPair j) (readRow r))
    (afterFrame q.1) (firstFrame q.1) q.2 &&
  all2 (fun _ a b => step (readRow a) (readRow b)) []
    (delimit (bitEncode boundary) ++ q.2) (q.2 ++ delimit (bitEncode boundary)) &&
  allF (fun w a => allF (fun p b => compatible (readRow p) (readRow b)) a w) q.2 q.2

private theorem append_boundary {w : List Bool} {rs : List Row} (hw : bitDecode w = some rs) :
    bitDecode (w ++ delimit (bitEncode boundary)) = some (rs ++ [boundary]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = _ at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have he : w ++ delimit (bitEncode boundary) =
      ((bs ++ [bitEncode boundary]).map delimit).flatten := by
    rw [blocks_decode_sound hb]
    simp
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp [List.mapM_cons, bitDecode_bitEncode]

private theorem verify_eq {x w : List Bool} {i : TwoStageHybridFlowShopInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = check i rs := by
  obtain ⟨hj, hd⟩ := decode_pair_fields hx
  have hd' : decodeNat (afterFrame x) = i.2 := Option.some.inj hd
  have hb : bitDecode (delimit (bitEncode boundary) ++ w) = some (boundary :: rs) := by
    simp [decode_list_delimit, bitDecode_bitEncode, hw]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check]
  rw [all2_decode (Q := fits i.2) hj hw (by
        intro a b j r ha hb
        rw [hd', readPair_eq ha, readRow_eq hb]),
      all2_decode (Q := step) hb (append_boundary hw) (by
        intro a b p q ha hb
        rw [readRow_eq ha, readRow_eq hb]),
      allF_decode (Q := fun p => rs.all (compatible p)) hw (by
        intro a p ha
        apply allF_decode hw
        intro b q hb
        rw [readRow_eq ha, readRow_eq hb])]
  simp

/-! ### Polynomial running time -/

open Cslib.Complexity in
private theorem polyDuration {s a e : List Bool → List Bool} (hs : IsPolyTime s)
    (ha : IsPolyTime a) (he : IsPolyTime e) :
    IsPolyTime fun x => decide (decodeNat (s x) + decodeNat (a x) = decodeNat (e x)) := by
  have norm : IsPolyTime fun p => encodeNat (decodeNat p) := by
    simpa only [← FramedCNF.normalizeNat_eq_encode_decode] using
      (show IsPolyTime (fun p => FramedCNF.normalizeNat p) from
        FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
  have instanceTime : IsPolyTime fun x =>
      Karp.encodeSS [decodeNat (s x), decodeNat (a x)] (decodeNat (e x)) := by
    simp only [Karp.encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact polyPack (he.comp norm) (polyPack (hs.comp norm) ((ha.comp norm).comp polyDelimit))
  have h := (polyPair instanceTime (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [Karp.SSVerify.ssCheck_encode, Karp.SSVerify.pick]

private theorem polyFits : IsPolyTime fun x => fits (decodeNat (firstFrame x))
    (readPair (firstFrame (afterFrame x))) (readRow (afterFrame (afterFrame x))) := by
  have job := polyAfterFrame.comp polyFirstFrame
  have row := polyAfterFrame.comp polyAfterFrame
  have tagMachine := row.comp polyFirstFrame
  have first := (row.comp polyAfterFrame).comp polyFirstFrame
  have second := (row.comp polyAfterFrame).comp polyAfterFrame
  have zero := polyConst []
  have times := combine Bool.and (polyNatLt zero (job.comp polyFirstFrame))
    (polyNatLt zero (job.comp polyAfterFrame))
  have tag := combine Bool.and times (polyNatLt zero (tagMachine.comp polyFirstFrame))
  have machine := combine Bool.and tag (polyNatLt (tagMachine.comp polyAfterFrame)
    (polyConst (encodeNat 2)))
  have h₁ := polyDuration (first.comp polyFirstFrame) (job.comp polyFirstFrame)
    (first.comp polyAfterFrame)
  have h₂ := polyDuration (second.comp polyFirstFrame) (job.comp polyAfterFrame)
    (second.comp polyAfterFrame)
  have prec := polyNotB (polyNatLt (second.comp polyFirstFrame) (first.comp polyAfterFrame))
  have due := polyNotB (polyNatLt polyFirstFrame (second.comp polyAfterFrame))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and machine h₁) h₂)
    prec) due

private theorem polyCompatible : IsPolyTime fun x =>
    compatible (readRow (firstFrame x)) (readRow (afterFrame x)) := by
  have disjoint {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun x => apart (readPair (a x)) (readPair (b x)) :=
    combine Bool.or (polyNotB (polyNatLt (hb.comp polyFirstFrame) (ha.comp polyAfterFrame)))
      (polyNotB (polyNatLt (ha.comp polyFirstFrame) (hb.comp polyAfterFrame)))
  have left := polyFirstFrame.comp polyFirstFrame
  have right := polyAfterFrame.comp polyFirstFrame
  have tags := polyNatEq (left.comp polyFirstFrame) (right.comp polyFirstFrame)
  have machines := polyNatEq (left.comp polyAfterFrame) (right.comp polyAfterFrame)
  have l := polyFirstFrame.comp polyAfterFrame
  have r := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.or tags (combine Bool.and (combine Bool.or (polyNotB machines)
    (disjoint (l.comp polyFirstFrame) (r.comp polyFirstFrame)))
    (disjoint (l.comp polyAfterFrame) (r.comp polyAfterFrame)))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst := polyDecodable_prod (polyDecodable_list pair) polyDecodable_nat
  have cert := polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair pair))
  have valid := combine Bool.and (inst _ x) (cert _ w)
  have localChecks := polyAll2 (P := fun d j r => fits (decodeNat d) (readPair j) (readRow r))
    polyFits (x.comp polyAfterFrame) (x.comp polyFirstFrame) w
  have a := ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame).comp polyFirstFrame
  have b := ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame).comp polyFirstFrame
  have adjacent := polyAll2 (P := fun _ p q => step (readRow p) (readRow q))
    (combine Bool.or (polyNatEq b (polyConst [])) (polyNatLt a b)) (polyConst [])
    (polyPack (polyConst (bitEncode boundary)) w)
    (polyAppend w (polyConst (delimit (bitEncode boundary))))
  have inner := polyAllF (P := fun p q => compatible (readRow p) (readRow q))
    polyCompatible polyAfterFrame polyFirstFrame
  have pairs := polyAllF (P := fun v p => allF (fun a q => compatible (readRow a) (readRow q)) p v)
    inner w w
  apply polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and valid localChecks)
    adjacent) pairs)
  rintro ⟨u, v⟩
  have enc : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [verify, enc, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    Function.comp_apply]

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
      (delimit (bitEncode r)).length ≤ 30 * m + 15 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have htag : (j.val + 1).size ≤ m := Nat.size_le.mpr
      (lt_of_le_of_lt (by unfold m; omega) Nat.lt_two_pow_self)
    have hm : (μ j).val.size ≤ m := Nat.size_le.mpr
      (lt_of_le_of_lt (by unfold m; omega) Nat.lt_two_pow_self)
    have h₁ := time ((hf j).trans (Nat.le_add_right _ _ |>.trans (hd j)))
    have h₂ := time (hd j)
    have hs := time ((Nat.le_add_right _ _).trans ((hf j).trans
      ((Nat.le_add_right _ _).trans (hd j))))
    have ht := time ((Nat.le_add_right _ _).trans (hd j))
    change (delimit (delimit (bitEncode (j.val + 1, (μ j).val)) ++
      (delimit (bitEncode (s j, s j + (i.1.get j).1)) ++
        bitEncode (t j, t j + (i.1.get j).2)))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have bound (rs : List Row) (h : ∀ r ∈ rs, (delimit (bitEncode r)).length ≤ 30 * m + 15) :
      (bitEncode rs).length ≤ rs.length * (30 * m + 15) := by
    induction rs with
    | nil => exact Nat.zero_le _
    | cons r rs ih =>
      change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih fun a ha => h a (List.mem_cons_of_mem _ ha)) (h _ List.mem_cons_self)
  exact (bound _ short).trans (Nat.mul_le_mul_right _ (by simpa using hn))

/-- **TWO-STAGE HYBRID FLOW SHOP belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoStageHybridFlowShop_mem_NP :
    twoStageHybridFlowShopDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 30 * (Polynomial.X + 1) + Polynomial.C 15),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoStageHybridFlowShopInstance) x with
  | none => simp [twoStageHybridFlowShopDec, hx, verify]
  | some i =>
    simp only [twoStageHybridFlowShopDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, μ, s, t, h₁, h₂, hf, hd⟩
      refine ⟨bitEncode (List.ofFn (entry i μ s t)), ?_, ?_⟩
      · simpa using certificate_length hx μ hf hd
      · rw [verify_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw h₁ h₂ hf hd
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs => exact check_sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

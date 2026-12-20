/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# NP membership for the two-machine unit open shop with delays and release dates

Each job's certificate row records the total completion time before and after charging that
job, the two starts and the earliest permitted start of its second operation. The verifier
compares adjacent rows by zipping two copies offset by one. It allows gaps in the totals,
but charges at least one per job, so the incoming totals also serve as distinct job identifiers
when checking machine conflicts. This works even for identical jobs and an empty job list.

All five entries are at most the binary bound. Each addition check is a three-item SUBSET-SUM
verification with all items selected. The frame loops check the actual input and certificate,
including decodability, without iterating up to the numeric bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open UnitFlowShopTransportationDelaysReleaseTimes
  (UnitFlowShopTransportationDelaysReleaseTimesInstance Job releaseDate delay WellFormed)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Instance := UnitFlowShopTransportationDelaysReleaseTimesInstance

-- ((incoming total, outgoing total), (machine 0 start, machine 1 start), end of transfer)
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

private def charge (r : Row) := max r.2.1.1 r.2.1.2 + 1

private def jobOK (j : ℕ × ℕ) (r : Row) : Bool :=
  decide (j.1 ≤ min r.2.1.1 r.2.1.2) &&
  decide (min r.2.1.1 r.2.1.2 + j.2 + 1 = r.2.2) &&
  decide (r.2.2 ≤ max r.2.1.1 r.2.1.2) &&
  decide (r.1.1 + max r.2.1.1 r.2.1.2 + 1 = r.1.2)

private def apart (r s : Row) : Bool :=
  decide (r.1.1 = s.1.1) ||
    (!decide (r.2.1.1 = s.2.1.1) && !decide (r.2.1.2 = s.2.1.2))

private def boundary (K : ℕ) : Row := ((K, 0), (0, 0), 0)

private def linked (p : Row) (K : ℕ) (rs : List Row) : Bool :=
  ((p :: rs).zip (rs ++ [boundary K])).all fun q => decide (q.1.1.2 ≤ q.2.1.1)

private def check (i : Instance) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && ((i.1.zip rs).all fun q => jobOK q.1 q.2) &&
    rs.all (fun r => rs.all (apart r)) && linked (boundary i.2) i.2 rs

/-! ### Accumulating completion times -/

private theorem linked_cons (p r : Row) (K : ℕ) (rs : List Row) :
    linked p K (r :: rs) = true ↔ p.1.2 ≤ r.1.1 ∧ linked r K rs = true := by
  simp [linked]

-- Every outgoing total covers the charge. The next incoming total is at least that
-- large, so incoming totals distinguish jobs without a separate index field.
private theorem totals {n K : ℕ} (p : Row) (R : Fin n → Row)
    (hc : ∀ j, (R j).1.1 + charge (R j) = (R j).1.2)
    (hl : linked p K (List.ofFn R) = true) :
    p.1.2 + ∑ j, charge (R j) ≤ K ∧
    (∀ j, p.1.2 ≤ (R j).1.1 ∧ (R j).1.2 ≤ K) ∧
    Function.Injective (fun j => (R j).1.1) := by
  induction n generalizing p with
  | zero =>
    simp [linked, boundary] at hl
    exact ⟨by simpa, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [List.ofFn_succ, linked_cons] at hl
    obtain ⟨hs, hb, hi⟩ := ih (R 0) (fun j => R j.succ) (fun j => hc j.succ) hl.2
    have h0 := hc 0
    have hp : 0 < charge (R 0) := Nat.succ_pos _
    have hle := hl.1
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      omega
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨hle, by omega⟩
      | succ j => have := hb j; exact ⟨by omega, this.2⟩
    · intro j k h
      dsimp only at h
      cases j using Fin.cases <;> cases k using Fin.cases
      · rfl
      · rename_i k; have := hb k; omega
      · rename_i j; have := hb j; omega
      · exact congrArg Fin.succ (hi h)

private theorem makeRows {n K : ℕ} (p : Row) (a b t : Fin n → ℕ)
    (h : p.1.2 + ∑ j, (max (a j) (b j) + 1) ≤ K) :
    ∃ R : Fin n → Row, linked p K (List.ofFn R) = true ∧
      ∀ j, (R j).2 = ((a j, b j), min (a j) (b j) + t j + 1) ∧
        (R j).1.1 + charge (R j) = (R j).1.2 := by
  induction n generalizing p with
  | zero => exact ⟨Fin.elim0, by simpa [linked, boundary] using h, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← add_assoc] at h
    let r : Row := ((p.1.2, p.1.2 + (max (a 0) (b 0) + 1)), (a 0, b 0),
      min (a 0) (b 0) + t 0 + 1)
    obtain ⟨R, hl, hr⟩ := ih r (fun j => a j.succ) (fun j => b j.succ) (fun j => t j.succ) h
    refine ⟨Fin.cons r R, ?_, ?_⟩
    · simpa [List.ofFn_succ, linked_cons, r] using hl
    · intro j
      cases j using Fin.cases with
      | zero => simp [charge, r]
      | succ j => simpa using hr j

private theorem check_spec (i : Instance) (R : Job i → Row) :
    check i (List.ofFn R) = true ↔
      (∀ j, jobOK (i.1.get j) (R j) = true) ∧ (∀ j k, apart (R j) (R k) = true) ∧
      linked (boundary i.2) i.2 (List.ofFn R) = true := by
  have hz : i.1.zip (List.ofFn R) = List.ofFn fun j => (i.1.get j, R j) := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp [List.getElem_zip]
  simp only [check, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_ofFn_iff, and_assoc]

private theorem sound {i : Instance} {rs : List Row} (h : check i rs = true) :
    UnitOpenShopTransportationDelaysReleaseTimesFeasible i := by
  have hn : i.1.length = rs.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  let R : Job i → Row := fun j => rs.get (Fin.cast hn j)
  have hr : List.ofFn R = rs := (List.ofFn_congr hn.symm rs.get).symm.trans (List.ofFn_get rs)
  rw [← hr, check_spec] at h
  obtain ⟨hj, ha, hl⟩ := h
  simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨hs, -, hi⟩ := totals _ R (fun j => by
    rw [charge, ← add_assoc]; exact (hj j).2) hl
  have hd (j : Job i) : (R j).2.1.1 + 1 + delay i j ≤ (R j).2.1.2 ∨
      (R j).2.1.2 + 1 + delay i j ≤ (R j).2.1.1 := by
    unfold delay
    have := hj j
    omega
  let σ : Fin 2 → Job i → ℕ := fun m j => if m = 0 then (R j).2.1.1 else (R j).2.1.2
  refine ⟨σ, ⟨⟨?_, ?_, ?_⟩, hd⟩, ?_, ?_⟩
  · intro m j k he
    apply hi
    have := ha j k
    simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    unfold σ at he
    split at he <;> tauto
  · intro j m m' he
    have := hd j
    fin_cases m <;> fin_cases m' <;> simp [σ] at he ⊢ <;> omega
  · intro j k hp; exact False.elim (List.not_mem_nil hp)
  · intro m j
    have := (hj j).1.1.1
    unfold releaseDate σ
    split <;> omega
  · simpa [boundary, charge, σ] using hs

private theorem complete {i : Instance}
    (h : UnitOpenShopTransportationDelaysReleaseTimesFeasible i) :
    ∃ R : Job i → Row, check i (List.ofFn R) = true := by
  obtain ⟨σ, ⟨⟨hm, -⟩, hd⟩, hr, hs⟩ := h
  obtain ⟨R, hl, he⟩ := makeRows (K := i.2) (boundary i.2) (σ 0) (σ 1) (delay i)
    (by simpa [boundary])
  refine ⟨R, (check_spec i R).mpr ⟨?_, ?_, hl⟩⟩
  · intro j
    have h0 := hr 0 j
    have h1 := hr 1 j
    have ht := hd j
    have hc := (he j).2
    simp only [jobOK, (he j).1, Bool.and_eq_true, decide_eq_true_eq, delay]
    simp only [charge, (he j).1] at hc
    unfold releaseDate at h0 h1
    unfold delay at ht
    refine ⟨⟨⟨le_min h0 h1, trivial⟩, ?_⟩, by rwa [add_assoc]⟩
    omega
  · intro j k
    by_cases h : j = k
    · simp [apart, h]
    · simp [apart, (he j).1, (he k).1, (hm 0).ne h, (hm 1).ne h]

/-! ### Reading the check on raw bit strings -/

private abbrev Bits := List Bool

private def readPair (s : Bits) : ℕ × ℕ := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private def readRow (s : Bits) : Row :=
  (readPair (firstFrame s), readPair (firstFrame (afterFrame s)),
    decodeNat (afterFrame (afterFrame s)))

private def raw (x w : Bits) : Bool :=
  let edge := delimit (bitEncode (boundary (decodeNat (afterFrame x))))
  all2 (fun _ j r => jobOK (readPair j) (readRow r)) [] (firstFrame x) w &&
    allF (fun ws r => allF (fun a b => apart (readRow a) (readRow b)) r ws) w w &&
    all2 (fun _ a b => decide ((readRow a).1.2 ≤ (readRow b).1.1)) [] (edge ++ w) (w ++ edge)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && raw q.1 q.2

private theorem readPair_eq {s : Bits} {j : ℕ × ℕ} (h : bitDecode s = some j) :
    readPair s = j := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem readRow_eq {s : Bits} {r : Row} (h : bitDecode s = some r) : readRow s = r := by
  obtain ⟨hp, hr⟩ := decode_pair_fields h
  obtain ⟨ht, he⟩ := decode_pair_fields hr
  exact Prod.ext (readPair_eq hp) (Prod.ext (readPair_eq ht) (Option.some.inj he))

-- The second copy of the list ends with the budget row, even when the list is empty.
private theorem decode_end {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) (r : Row) :
    bitDecode (w ++ delimit (bitEncode r)) = some (rs ++ [r]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have he : w ++ delimit (bitEncode r) = ((bs ++ [bitEncode r]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp

private theorem raw_eq {x w : Bits} {i : Instance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : raw x w = check i rs := by
  obtain ⟨hj, hK⟩ := decode_pair_fields hx
  have hstart : bitDecode (delimit (bitEncode (boundary i.2)) ++ w) =
      some (boundary i.2 :: rs) := by
    simp [decode_list_delimit, hw]
  have hrows : allF (fun ws r => allF (fun a b => apart (readRow a) (readRow b)) r ws) w w =
      rs.all (fun r => rs.all (apart r)) := by
    refine allF_decode hw fun a r ha => allF_decode hw fun b t hb => ?_
    rw [readRow_eq ha, readRow_eq hb]
  simp only [raw, (Option.some.inj hK : decodeNat (afterFrame x) = i.2), hrows,
    all2_decode (P := fun _ j r => jobOK (readPair j) (readRow r)) (c := [])
      (Q := jobOK) hj hw (fun a b j r ha hb => by rw [readPair_eq ha, readRow_eq hb]),
    all2_decode (P := fun _ a b => decide ((readRow a).1.2 ≤ (readRow b).1.1)) (c := [])
      (Q := fun p r : Row => decide (p.1.2 ≤ r.1.1)) hstart
      (decode_end hw (boundary i.2)) (fun a b p r ha hb => by rw [readRow_eq ha, readRow_eq hb]),
    List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and,
    check, linked]

/-! ### Certificate size -/

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {R : Job i → Row} (h : check i (List.ofFn R) = true) :
    (bitEncode (List.ofFn R)).length ≤ 44 * (x.length + 1) ^ 2 := by
  obtain ⟨hj, -, hl⟩ := (check_spec i R).mp h
  simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨-, hb, -⟩ := totals _ R (fun j => by
    rw [charge, ← add_assoc]; exact (hj j).2) hl
  have hK : i.2.size ≤ x.length + 1 := by
    have hk : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
    have hn := length_normalizeNat_le (afterFrame x)
    rw [normalizeNat_eq_encode_decode, hk, BinaryNatEncoding.length_encodeNat] at hn
    exact hn.trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
  have hrow (j : Job i) : (delimit (bitEncode (R j))).length ≤ 44 * (x.length + 1) := by
    have ht := (hb j).2
    have hc := hj j
    have bound (m : ℕ) (hm : m ≤ i.2) : m.size ≤ x.length + 1 := (Nat.size_le_size hm).trans hK
    have h₁ := bound (R j).1.1 (by omega)
    have h₂ := bound (R j).1.2 ht
    have h₃ := bound (R j).2.1.1 (by omega)
    have h₄ := bound (R j).2.1.2 (by omega)
    have h₅ := bound (R j).2.2 (by omega)
    change (delimit (delimit (bitEncode (R j).1) ++
      (delimit (bitEncode (R j).2.1) ++ bitEncode (R j).2.2))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hlist (rs : List Row) (hr : ∀ r ∈ rs, (delimit (bitEncode r)).length ≤ 44 * (x.length + 1)) :
      (bitEncode rs).length ≤ rs.length * (44 * (x.length + 1)) := by
    induction rs with
    | nil => exact Nat.zero_le _
    | cons r rs ih =>
      change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add (ih fun s hs => hr s (List.mem_cons_of_mem _ hs)) (hr r (by simp))
  refine (hlist _ (List.forall_mem_ofFn_iff.mpr hrow)).trans ?_
  rw [List.length_ofFn]
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  nlinarith

/-! ### Polynomial time on the canonical encoding -/

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  rw [Bool.eq_iff_iff]
  simp

-- Both a transfer and a completion cost have the form `a + b + 1`. Normalize all
-- payloads before applying the canonical SUBSET-SUM verifier with a fixed mask.
private theorem polyPlusOne {a b c : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) + 1 = decodeNat (c s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have h := polyPack (hc.comp hn) (polyPack (ha.comp hn)
    (polyPack (hb.comp hn) (polyConst (delimit (encodeNat 1)))))
  convert (polyPair h (polyConst [true, true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  change _ = Cslib.Complexity.Karp.SSVerify.ssCheck
    (Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s), 1] (decodeNat (c s)))
    [true, true, true]
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick, add_assoc]

private theorem polyJob {j r : Bits → Bits} (hj : IsPolyTime j) (hr : IsPolyTime r) :
    IsPolyTime fun s => jobOK (readPair (j s)) (readRow (r s)) := by
  have ht := (hr.comp polyAfterFrame).comp polyFirstFrame
  have ha := ht.comp polyFirstFrame
  have hb := ht.comp polyAfterFrame
  have hmin := polyIte (polyLe ha hb) ha hb
  have hmax := polyIte (polyLe ha hb) hb ha
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (polyLe (hj.comp polyFirstFrame) hmin)
    (polyPlusOne hmin (hj.comp polyAfterFrame) ((hr.comp polyAfterFrame).comp polyAfterFrame)))
    (polyLe ((hr.comp polyAfterFrame).comp polyAfterFrame) hmax))
    (polyPlusOne ((hr.comp polyFirstFrame).comp polyFirstFrame) hmax
      ((hr.comp polyFirstFrame).comp polyAfterFrame))
  convert h using 2 with s
  simp only [jobOK, readPair, readRow, Function.comp_apply, decide_eq_true_eq, apply_ite,
    min_def, max_def]

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have ha := (f.comp g).comp f
  have hb := (g.comp g).comp f
  have hpair : IsPolyTime fun s => apart (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.or (polyNatEq ((f.comp f).comp f) ((g.comp f).comp f))
      (combine Bool.and (polyNotB (polyNatEq (ha.comp f) (hb.comp f)))
        (polyNotB (polyNatEq (ha.comp g) (hb.comp g))))
  have hedge : IsPolyTime fun s =>
      delimit (bitEncode (boundary (decodeNat (afterFrame (x s))))) := by
    have hn := (hx.comp g).comp NormalizeMachine.isPolyTime_normalizeNat
    have h := (polyPack (polyPack hn (polyConst (encodeNat 0)))
      (polyConst (bitEncode (boundary 0).2))).comp polyDelimit
    convert h using 2 with s
    simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
    rfl
  exact combine Bool.and (combine Bool.and
    (polyAll2 (P := fun _ a b => jobOK (readPair a) (readRow b))
      (polyJob (g.comp f) (g.comp g)) (polyConst []) (hx.comp f) hw)
    (polyAllF (P := fun ws r => allF (fun a b => apart (readRow a) (readRow b)) r ws)
      (polyAllF (P := fun a b => apart (readRow a) (readRow b)) hpair g f) hw hw))
    (polyAll2 (P := fun _ a b => decide ((readRow a).1.2 ≤ (readRow b).1.1))
      (polyLe (((g.comp f).comp f).comp g) (((g.comp g).comp f).comp f)) (polyConst [])
      (polyAppend hedge hw) (polyAppend hw hedge))

private theorem polyVerify : IsPolyTime verify := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have jobs : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list pair) polyDecodable_nat
  have rows : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair polyDecodable_nat))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  apply polyFromRaw (combine Bool.and (combine Bool.and (jobs _ hx) (rows _ hw)) (polyRaw hx hw))
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopTransportationDelaysReleaseTimes_mem_NP :
    unitOpenShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 44 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [unitOpenShopTransportationDelaysReleaseTimesDec, verify, hx]
  | some i =>
    simp only [unitOpenShopTransportationDelaysReleaseTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨R, hr⟩ := complete h
      refine ⟨bitEncode (List.ofFn R), by simpa using short hx hr, ?_⟩
      simp [verify, hx, raw_eq hx (bitDecode_bitEncode (List.ofFn R)), hr]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        exact ⟨trivial, sound (rs := rs) (by simpa [verify, hx, hw, raw_eq hx hw] using hv)⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

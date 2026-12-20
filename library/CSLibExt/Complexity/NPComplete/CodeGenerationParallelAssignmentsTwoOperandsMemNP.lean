/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperandsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Code generation for parallel assignments with at most two operands belongs to NP

The certificate gives the execution rank of each assignment and a list of at most `K` ranks
whose overwritten variables may be read later. To check that the ranks form a permutation, require
that every positive number among `n` and the listed ranks has a predecessor in the list. This forces
all `n` ranks to occur without generating a range from a binary integer. Each operand is checked
against the rank table: if its rank is strictly earlier, that rank must be on the saved list.

The polynomial-time proof implements the successor test with the SUBSET-SUM verifier on two
summands. On well-formed instances the number of operand lists bounds the number of entries
in each part of the constructed certificate, giving a bound of `6 (|x| + 1)²` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands

open CodeGenerationParallelAssignments
  (CodeGenerationParallelAssignmentsInstance CodeGenerationParallelAssignmentsFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Certificate := List ℕ × List ℕ

private def HasPred (rs : List ℕ) (r : ℕ) : Prop :=
  r = 0 ∨ ∃ p ∈ rs, p + 1 = r

private def Row (rs saved b : List ℕ) (r : ℕ) : Prop :=
  b.length ≤ 2 ∧ b.Nodup ∧ ∀ v ∈ b,
    v < rs.length ∧ (rs.getD v 0 < r → rs.getD v 0 ∈ saved)

private def Valid (i : CodeGenerationParallelAssignmentsInstance) (c : Certificate) : Prop :=
  c.1.length = i.1 ∧ 0 < i.2.2 ∧ c.2.length ≤ i.2.2 ∧ HasPred c.1 i.1 ∧
  (∀ r ∈ c.1, r < c.1.length ∧ HasPred c.1 r) ∧ i.2.1.length = c.1.length ∧
  ∀ p ∈ i.2.1.zip c.1, Row c.1 c.2 p.1 p.2

/-- Downward closure from `n` forces a length-`n` rank table to be a bijection. -/
private theorem rankPerm {rs : List ℕ} {n : ℕ} (hlen : rs.length = n) (hn : HasPred rs n)
    (hr : ∀ r ∈ rs, r < rs.length ∧ HasPred rs r) :
    ∃ π : Equiv.Perm (Fin n), ∀ p, rs.getD (π p) 0 = p.val := by
  have hidx (v : Fin n) : v.val < rs.length := hlen.symm ▸ v.isLt
  let rank : Fin n → Fin n := fun v =>
    ⟨rs[v.val], (hr _ (List.getElem_mem (hidx v))).1.trans_eq hlen⟩
  have hall (k : ℕ) (hk : k ≤ n) : HasPred rs k := by
    induction hk using Nat.decreasingInduction with
    | self => exact hn
    | of_succ k _ ih =>
      obtain h | ⟨p, hp, he⟩ := ih
      · omega
      · exact (show p = k by omega) ▸ (hr p hp).2
  have hs : Function.Surjective rank := by
    intro p
    obtain h | ⟨k, hk, he⟩ := hall (p.val + 1) p.isLt
    · omega
    obtain ⟨v, hv, hvk⟩ := List.getElem_of_mem hk
    exact ⟨⟨v, hv.trans_eq hlen⟩, Fin.ext (hvk.trans (Nat.succ.inj he))⟩
  let e := Equiv.ofBijective rank ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨e.symm, fun p => ?_⟩
  rw [List.getD_eq_getElem _ _ (hidx _)]
  exact congrArg Fin.val (e.apply_symm_apply p)

private theorem sound {i : CodeGenerationParallelAssignmentsInstance} {c : Certificate}
    (h : Valid i c) : WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i := by
  obtain ⟨hlen, hK, hsave, hn, hr, hb, rows⟩ := h
  have atRow (j : Fin i.1) : Row c.1 c.2 (i.2.1.getD j []) (c.1.getD j 0) := by
    have hj : j.val < c.1.length := j.isLt.trans_eq hlen.symm
    have hz : j.val < (i.2.1.zip c.1).length := by simp [hb, hj]
    have hrow := rows _ (List.getElem_mem hz)
    rw [List.getElem_zip] at hrow
    rw [List.getD_eq_getElem _ _ (hj.trans_eq hb.symm), List.getD_eq_getElem _ _ hj]
    exact hrow
  have each (b) (hmem : b ∈ i.2.1) : b.length ≤ 2 ∧ b.Nodup ∧ ∀ v ∈ b, v < i.1 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hrow := atRow ⟨j, hj.trans_eq (hb.trans hlen)⟩
    rw [List.getD_eq_getElem _ _ hj] at hrow
    exact ⟨hrow.1, hrow.2.1, fun v hv => (hrow.2.2 v hv).1.trans_eq hlen⟩
  refine ⟨⟨⟨hb.trans hlen, fun b h => (each b h).2, hK⟩, fun b h => (each b h).1⟩, ?_⟩
  obtain ⟨π, hπ⟩ := rankPerm hlen hn hr
  refine ⟨π, ?_⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  refine le_trans (Set.ncard_le_ncard (t := ↑c.2.toFinset) ?_) ?_
  · rintro _ ⟨p, ⟨q, hpq, hread⟩, rfl⟩
    have hsaved := ((atRow (π q)).2.2 _ hread).2
    rw [hπ, hπ] at hsaved
    exact List.mem_toFinset.mpr (hsaved hpq)
  · rw [Set.ncard_coe_finset]
    exact c.2.toFinset_card_le.trans hsave

/-- Use the inverse permutation for ranks and save exactly the positions read later. -/
private theorem complete {i : CodeGenerationParallelAssignmentsInstance} (hw : WellFormed i)
    (hf : CodeGenerationParallelAssignmentsFeasible i) :
    ∃ c : Certificate, Valid i c ∧ (bitEncode c).length ≤ 6 * (i.1 + 1) ^ 2 := by
  classical
  obtain ⟨⟨hb, hsets, hK⟩, htwo⟩ := hw
  obtain ⟨π, hπ⟩ := hf
  let rs := List.ofFn fun v => (π.symm v).val
  let bad := {p : Fin i.1 | ∃ q, p < q ∧ (π p).val ∈ i.2.1.getD (π q) []}
  let saved := (bad.toFinset.toList.map Fin.val)
  have hlen : rs.length = i.1 := List.length_ofFn
  have hget (v : Fin i.1) : rs.getD v 0 = (π.symm v).val := by
    rw [List.getD_eq_getElem _ _ (v.isLt.trans_eq hlen.symm), List.getElem_ofFn]
  have hr (r) (h : r ∈ rs) : r < i.1 := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp h
    exact (π.symm v).isLt
  have hpred (r) (h : r ≤ i.1) : HasPred rs r := by
    cases r with
    | zero => exact Or.inl rfl
    | succ r =>
      refine Or.inr ⟨r, List.mem_ofFn.mpr ⟨π ⟨r, h⟩, ?_⟩, rfl⟩
      simp
  have hs : saved.length = bad.ncard := by simp [saved, Set.ncard_eq_toFinset_card']
  refine ⟨(rs, saved), ⟨hlen, hK, hs.trans_le hπ, hpred _ le_rfl,
    fun r h => ⟨(hr r h).trans_eq hlen.symm, hpred r (hr r h).le⟩,
    hb.trans hlen.symm, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    have hjb : j < i.2.1.length := (List.length_zip ▸ hj : j < min _ _).trans_le (min_le_left _ _)
    let a : Fin i.1 := ⟨j, hjb.trans_eq hb⟩
    have hm := List.getElem_mem hjb
    refine ⟨htwo _ hm, (hsets _ hm).1, fun v hv => ?_⟩
    let u : Fin i.1 := ⟨v, (hsets _ hm).2 v hv⟩
    refine ⟨u.isLt.trans_eq hlen.symm, ?_⟩
    change rs.getD u 0 < (List.ofFn fun w => (π.symm w).val)[j] → rs.getD u 0 ∈ saved
    rw [hget, List.getElem_ofFn]
    intro hlt
    refine List.mem_map.mpr ⟨π.symm u, Finset.mem_toList.mpr (Set.mem_toFinset.mpr ?_), rfl⟩
    refine ⟨π.symm a, hlt, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, List.getD_eq_getElem _ _ hjb]
    exact hv
  · have h₁ := bounded_nat_list_encode_length_le rs i.1 hlen.le hr
    have h₂ := bounded_nat_list_encode_length_le saved i.1 (by
      rw [hs]; simpa using bad.ncard_le_card) (by
        intro r h
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
        exact p.isLt)
    change (delimit (bitEncode rs) ++ bitEncode saved).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith

/-! ### Verifier on raw strings -/

private def predRaw (rs r : List Bool) : Bool :=
  r.isEmpty || anyF (fun d p => decide (decodeNat p + 1 = decodeNat d)) r rs

private def rankRaw (rs r : List Bool) : Bool := frameLt r rs && predRaw rs r

-- The context packs the rank of the reader followed by the whole certificate.
private def operandRaw (ctx v : List Bool) : Bool :=
  let rs := firstFrame (afterFrame ctx)
  let p := frameAt v rs
  frameLt v rs && (!decide (decodeNat p < decodeNat (firstFrame ctx)) ||
    anyF (fun a b => decide (decodeNat a = decodeNat b)) p (afterFrame (afterFrame ctx)))

private def smallSetRaw (b : List Bool) : Bool :=
  !frameLt (encodeNat 2) b && (!frameLt (encodeNat 1) b ||
    !decide (decodeNat (frameAt (encodeNat 0) b) = decodeNat (frameAt (encodeNat 1) b)))

private def rowRaw (w b r : List Bool) : Bool :=
  smallSetRaw b && allF operandRaw (delimit r ++ w) b

private def raw (x w : List Bool) : Bool :=
  let rs := firstFrame w
  let k := afterFrame (afterFrame x)
  frameCountEq (firstFrame x) rs && (!k.isEmpty && (!frameLt k (afterFrame w) &&
    (predRaw rs (firstFrame x) && (allF rankRaw rs rs &&
      all2 rowRaw w (firstFrame (afterFrame x)) rs))))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CodeGenerationParallelAssignmentsInstance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2)

private theorem predRaw_iff {s : List Bool} {rs : List ℕ} (hs : bitDecode s = some rs)
    (r : List Bool) : predRaw s r = true ↔ HasPred rs (decodeNat r) := by
  rw [predRaw, anyF_decode (Q := fun p => decide (p + 1 = decodeNat r)) hs
    (fun b p h => by rw [show decodeNat b = p from Option.some.inj h])]
  simp [HasPred, decodeNat_eq_zero_iff]

private theorem operandRaw_iff {w : List Bool} {c : Certificate} (hw : bitDecode w = some c)
    (r v : List Bool) : operandRaw (delimit r ++ w) v = true ↔
      decodeNat v < c.1.length ∧
      (c.1.getD (decodeNat v) 0 < decodeNat r → c.1.getD (decodeNat v) 0 ∈ c.2) := by
  obtain ⟨hr, ht⟩ := decode_pair_fields hw
  simp only [operandRaw, afterFrame_delimit, firstFrame_delimit, frameLt_decode hr,
    Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hv => ?_
  rw [anyF_decode (Q := fun t => decide (decodeNat (frameAt v (firstFrame w)) = t)) ht
    (fun b t h => by rw [show decodeNat b = t from Option.some.inj h]),
    show decodeNat (frameAt v (firstFrame w)) = c.1[decodeNat v] from
      Option.some.inj (frameAt_decode hr hv), List.getD_eq_getElem _ _ hv]
  simp [imp_iff_not_or]

private theorem smallSetRaw_iff {s : List Bool} {b : List ℕ} (hb : bitDecode s = some b) :
    smallSetRaw s = true ↔ b.length ≤ 2 ∧ b.Nodup := by
  simp only [smallSetRaw, frameLt_decode hb, decode_encodeNat, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine and_congr_right fun h => ?_
  by_cases h₁ : b.length ≤ 1
  · simp only [h₁, true_or, true_iff]
    match b with
    | [] | [_] => simp
    | _ :: _ :: _ => simp at h₁
  · have hget (j : ℕ) (hj : j < b.length) : decodeNat (frameAt (encodeNat j) s) = b[j] := by
      have he : decodeNat (encodeNat j) < b.length := by simpa
      have := (Option.some.inj (frameAt_decode hb he) :
        decodeNat (frameAt (encodeNat j) s) = b[decodeNat (encodeNat j)])
      simpa using this
    rw [hget 0 (by omega), hget 1 (by omega)]
    match b with
    | [] | [_] => simp at h₁
    | [a, d] => simp
    | _ :: _ :: _ :: _ => simp at h

private theorem rowRaw_iff {w b : List Bool} {c : Certificate} {bs : List ℕ}
    (hw : bitDecode w = some c) (hb : bitDecode b = some bs) (r : List Bool) :
    rowRaw w b r = true ↔ Row c.1 c.2 bs (decodeNat r) := by
  rw [rowRaw, Bool.and_eq_true, smallSetRaw_iff hb, and_assoc]
  let ok (v : ℕ) := decide (v < c.1.length ∧
    (c.1.getD v 0 < decodeNat r → c.1.getD v 0 ∈ c.2))
  rw [allF_decode (Q := ok) hb (fun v k h => by
    rw [Bool.eq_iff_iff, operandRaw_iff hw, show decodeNat v = k from Option.some.inj h]
    simp only [ok, decide_eq_true_eq])]
  simp only [Row, List.all_eq_true, ok, decide_eq_true_eq]

private theorem raw_iff {x w : List Bool} {i : CodeGenerationParallelAssignmentsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    raw x w = true ↔ Valid i c := by
  classical
  obtain ⟨hn, hi⟩ := decode_pair_fields hx
  obtain ⟨hb, hk⟩ := decode_pair_fields hi
  obtain ⟨hr, ht⟩ := decode_pair_fields hw
  have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have hrank := allF_decode (P := rankRaw) (c := firstFrame w)
    (Q := fun r => decide (r < c.1.length ∧ HasPred c.1 r)) hr fun r k h => by
      rw [Bool.eq_iff_iff, rankRaw, Bool.and_eq_true, frameLt_decode hr, predRaw_iff hr,
        show decodeNat r = k from Option.some.inj h, decide_eq_true_eq, decide_eq_true_eq]
  have hrows := all2_decode (P := rowRaw) (c := w)
    (Q := fun b r => decide (Row c.1 c.2 b r)) hb hr fun b r bs k hbs h => by
      rw [Bool.eq_iff_iff, rowRaw_iff hw hbs, show decodeNat r = k from Option.some.inj h,
        decide_eq_true_eq]
  simp only [raw, hrank, hrows, frameCountEq_decode hr, predRaw_iff hr, frameLt_decode ht,
    hn', hk', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq, Valid]
  rw [← hk', Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  simp

/-! ### Polynomial time and membership -/

open Cslib.Complexity FramedCNF Karp

-- Compare the target with the sum of the predecessor and one, normalizing both inputs.
private theorem polySuccTest : IsPolyTime fun s =>
    decide (decodeNat (afterFrame s) + 1 = decodeNat (firstFrame s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have h := (polyPair (polyPack (polyFirstFrame.comp hn)
    (polyPack (polyAfterFrame.comp hn) (polyConst (delimit (encodeNat 1)))))
    (polyConst [true, true])).comp isPolyTime_ssCheck
  refine Eq.mp (congrArg IsPolyTime (funext fun s => ?_)) h
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  change SSVerify.ssCheck (encodeSS [decodeNat (afterFrame s), 1] (decodeNat (firstFrame s)))
    [true, true] = _
  rw [Bool.eq_iff_iff, SSVerify.ssCheck_encode, decide_eq_true_eq]
  simp [SSVerify.pick]

private theorem polyPredRaw {rs r : List Bool → List Bool} (hs : IsPolyTime rs)
    (hr : IsPolyTime r) : IsPolyTime fun s => predRaw (rs s) (r s) :=
  combine Bool.or (hr.comp polyIsEmpty) (polyAnyF (P := fun d p =>
    decide (decodeNat p + 1 = decodeNat d)) polySuccTest hr hs)

private theorem polyRowRaw : IsPolyTime fun s => rowRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have b := a.comp f
  have hsmall : IsPolyTime fun s => smallSetRaw (firstFrame (afterFrame s)) :=
    combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat 2)) b))
      (combine Bool.or (polyNotB (polyFrameLt (polyConst (encodeNat 1)) b))
        (polyNotB (polyNatEq (polyFrameAt (polyConst (encodeNat 0)) b)
          (polyFrameAt (polyConst (encodeNat 1)) b))))
  have hrs := (f.comp a).comp f
  have hp := polyFrameAt a hrs
  have hop : IsPolyTime fun s => operandRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt a hrs) (combine Bool.or (polyNotB (polyNatLt hp (f.comp f)))
      (polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y))
        (polyNatEq f a) hp ((f.comp a).comp a)))
  exact combine Bool.and hsmall (polyAllF hop (polyPack (a.comp a) f) b)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have rs := w.comp f
  have k := (x.comp a).comp a
  have hrank : IsPolyTime fun s => rankRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt a f) (polyPredRaw f a)
  have hraw : IsPolyTime fun s => raw (unframeBits (firstFrame s)) (unframeBits (afterFrame s)) :=
    combine Bool.and (polyFrameCountEq (x.comp f) rs) (combine Bool.and (polyNotB
      (k.comp polyIsEmpty)) (combine Bool.and (polyNotB (polyFrameLt k (w.comp a)))
        (combine Bool.and (polyPredRaw rs (x.comp f)) (combine Bool.and (polyAllF hrank rs rs)
          (polyAll2 polyRowRaw w ((x.comp a).comp f) rs)))))
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable CodeGenerationParallelAssignmentsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hl)
      polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod hl hl
  refine polyFromRaw (combine Bool.and (hi _ x) (combine Bool.and (hc _ w) hraw)) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationParallelAssignmentsTwoOperands_mem_NP :
    codeGenerationParallelAssignmentsTwoOperandsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CodeGenerationParallelAssignmentsInstance) x with
  | none => simp [codeGenerationParallelAssignmentsTwoOperandsDec, verify, hx]
  | some i =>
    simp only [codeGenerationParallelAssignmentsTwoOperandsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · have hn : i.1 ≤ x.length := hw.1.1.symm.trans_le (decoded_middle_list_length_le hx)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact hlen.trans (by gcongr)
      · simp [verify, hx, bitDecode_bitEncode, (raw_iff hx (bitDecode_bitEncode c)).mpr hc]
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        simp only [verify, Bool.and_eq_true] at h
        exact sound ((raw_iff hx hw).mp h.2.2)

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands

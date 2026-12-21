/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Latin square completion belongs to NP

The witness consists of a list of indices and the completed grid. Rather than loop up to a
binary input `n`, the verifier scans the supplied list, checking that it contains zero and is
closed under successor below `n`. This covers every index even if the list is unordered or
contains duplicates. For each `j < n` the symbol `j + 1` must occur in every row and column;
since each line has length `n`, these tests suffice for permutation. The same loops check that
the completion preserves the given entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le)

private abbrev Grid := List (List ℕ)
private abbrev Bits := List Bool

/-! ### What the verifier checks -/

private def Valid (i : LatinSquareCompletionInstance) (J : List ℕ) (C : Grid) : Prop :=
  WellFormed i ∧ C.length = i.1 ∧ (∀ row ∈ C, row.length = i.1) ∧ 0 ∈ J ∧
    ∀ j ∈ J, j < i.1 → j + 1 ∈ J ∧ (∀ row ∈ C, j + 1 ∈ row) ∧
      ∀ c ∈ J, c < i.1 → (∃ row ∈ C, j + 1 = row.getD c 0) ∧
        ((i.2.getD j []).getD c 0 = 0 ∨ (i.2.getD j []).getD c 0 = (C.getD j []).getD c 0)

private theorem perm_symbols {n : ℕ} {line : List ℕ} (hl : line.length = n)
    (h : ∀ j < n, j + 1 ∈ line) : line.Perm ((List.range n).map (· + 1)) := by
  have hd : ((List.range n).map (· + 1)).Nodup := List.nodup_range.map Nat.succ_injective
  refine ((hd.subperm fun a ha => ?_).perm_of_length_le (by simp [hl])).symm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  exact h j (List.mem_range.mp hj)

private theorem valid_sound {i : LatinSquareCompletionInstance} {J : List ℕ} {C : Grid}
    (h : Valid i J C) : WellFormed i ∧ LatinSquareCompletionFeasible i := by
  obtain ⟨hw, hl, hr, h0, hstep⟩ := h
  have cover (j : ℕ) (hj : j < i.1) : j ∈ J := by
    induction j with
    | zero => exact h0
    | succ j ih => exact (hstep j (ih (by omega)) (by omega)).1
  refine ⟨hw, C, hl, hr, ?_, ?_, ?_⟩
  · intro r hrc c hc
    exact ((hstep r (cover r hrc) hrc).2.2 c (cover c hc) hc).2
  · intro r hrc
    have hm : C.getD r [] ∈ C := by
      rw [List.getD_eq_getElem _ _ (show r < C.length by omega)]
      exact List.getElem_mem _
    exact perm_symbols (hr _ hm) fun j hj => (hstep j (cover j hj) hj).2.1 _ hm
  · intro c hc
    refine perm_symbols (by simp) fun j hj => ?_
    obtain ⟨row, hrow, he⟩ := ((hstep j (cover j hj) hj).2.2 c (cover c hc) hc).1
    obtain ⟨r, hrc, rfl⟩ := List.mem_iff_getElem.mp hrow
    refine List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
    rw [List.getD_eq_getElem _ _ hrc]
    exact he.symm

private theorem valid_complete {i : LatinSquareCompletionInstance} (hw : WellFormed i)
    (hf : LatinSquareCompletionFeasible i) : ∃ C, Valid i (List.range (i.1 + 1)) C := by
  obtain ⟨C, hl, hr, hagree, hrows, hcols⟩ := hf
  refine ⟨C, hw, hl, hr, List.mem_range.mpr (by omega), fun j _ hj =>
    ⟨List.mem_range.mpr (by omega), ?_, fun c _ hc => ⟨?_, hagree j hj c hc⟩⟩⟩
  · intro row hm
    obtain ⟨r, hrc, rfl⟩ := List.mem_iff_getElem.mp hm
    have hp := hrows r (by omega)
    rw [List.getD_eq_getElem _ _ hrc] at hp
    exact hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hj))
  · have hm := (hcols c hc).mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hj))
    obtain ⟨r, hrc, he⟩ := List.mem_map.mp hm
    refine ⟨C.getD r [], ?_, he.symm⟩
    rw [List.getD_eq_getElem _ _ (show r < C.length by simpa [hl] using List.mem_range.mp hrc)]
    exact List.getElem_mem _

/-! ### The verifier on bit strings -/

private def inputRow (N row : Bits) : Bool :=
  frameCountEq N row && allF (fun n a => !decide (decodeNat n < decodeNat a)) N row

private def successor (j a : Bits) : Bool := decide (decodeNat j + 1 = decodeNat a)

-- The context consists of a column index and a symbol index.
private def occursAt (p row : Bits) : Bool :=
  successor (afterFrame p) (frameAt (firstFrame p) row)

-- The context is a symbol index followed by the input and the certificate.
private def columnCheck (u c : Bits) : Bool :=
  let j := firstFrame u
  let x := firstFrame (afterFrame u)
  let C := afterFrame (afterFrame (afterFrame u))
  let a := frameAt c (frameAt j (afterFrame x))
  !decide (decodeNat c < decodeNat (firstFrame x)) ||
    (anyF occursAt (delimit c ++ j) C &&
      (decide (decodeNat a = 0) || decide (decodeNat a = decodeNat (frameAt c (frameAt j C)))))

-- The context is the input followed by the certificate.
private def indexCheck (t j : Bits) : Bool :=
  let J := firstFrame (afterFrame t)
  let C := afterFrame (afterFrame t)
  !decide (decodeNat j < decodeNat (firstFrame (firstFrame t))) ||
    (anyF successor j J && (allF (fun k row => anyF successor k row) j C &&
      allF columnCheck (delimit j ++ t) J))

private def checkRaw (x w : Bits) : Bool :=
  let N := firstFrame x
  let G := afterFrame x
  let J := firstFrame w
  let C := afterFrame w
  (decide (0 < decodeNat N) && (frameCountEq N G && allF inputRow N G)) &&
    (frameCountEq N C && (allF frameCountEq N C &&
      (anyF (fun _ a => decide (decodeNat a = 0)) [] J &&
        allF indexCheck (delimit x ++ w) J)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := LatinSquareCompletionInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × Grid) q.2).isSome && checkRaw q.1 q.2

/-! ### Correctness on all decodable strings -/

private theorem allF_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {xs : List α} (hx : bitDecode x = some xs)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx]
  · simp
  · intro b a ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h b a ha]

private theorem anyF_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {xs : List α} (hx : bitDecode x = some xs)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ xs, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx]
  · simp
  · intro b a ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h b a ha]

-- The empty frame decodes to the default both for rows and for numbers.
private theorem decode_at {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α} {d : α}
    (hd : bitDecode [] = some d) (hx : bitDecode x = some xs) (j : Bits) :
    bitDecode (frameAt j x) = some (xs.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode hx hj
  · have hlt : frameLt j x = false := by simp [frameLt_decode hx, hj]
    rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    cases hb : undelimitBlocks x with
    | none => simpa [frameAt, hb] using hd
    | some bs =>
      simp only [frameLt, hb, decide_eq_false_iff_not, not_lt] at hlt
      simpa [frameAt, hb, List.getElem?_eq_none hlt] using hd

private theorem cell_eq {x : Bits} {G : Grid} (h : bitDecode x = some G) (j c : Bits) :
    decodeNat (frameAt c (frameAt j x)) = (G.getD (decodeNat j) []).getD (decodeNat c) 0 :=
  Option.some.inj (decode_at (d := 0) rfl (decode_at (d := []) rfl h j) c)

private theorem columnCheck_iff {x w : Bits} {i : LatinSquareCompletionInstance} {C : Grid}
    (hx : bitDecode x = some i) (hC : bitDecode (afterFrame w) = some C) (j c : Bits) :
    columnCheck (delimit j ++ (delimit x ++ w)) c = true ↔
      decodeNat c < i.1 → (∃ row ∈ C, decodeNat j + 1 = row.getD (decodeNat c) 0) ∧
        ((i.2.getD (decodeNat j) []).getD (decodeNat c) 0 = 0 ∨
          (i.2.getD (decodeNat j) []).getD (decodeNat c) 0 =
            (C.getD (decodeNat j) []).getD (decodeNat c) 0) := by
  obtain ⟨hn, hg⟩ := decode_pair_fields hx
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  simp only [columnCheck, firstFrame_delimit, afterFrame_delimit, en, cell_eq hg, cell_eq hC,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq, ← imp_iff_not_or]
  apply imp_congr_right
  intro _
  refine and_congr_left' (anyF_iff hC ?_)
  intro b row hb
  have e : decodeNat (frameAt c b) = row.getD (decodeNat c) 0 :=
    Option.some.inj (decode_at (d := 0) rfl hb c)
  simp [occursAt, successor, e]

private theorem successor_iff {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) (j : Bits) :
    anyF successor j x = true ↔ decodeNat j + 1 ∈ xs := by
  rw [anyF_iff (Q := fun a => decodeNat j + 1 = a) hx]
  · simp
  · intro b a hb
    have e : decodeNat b = a := Option.some.inj hb
    simp [successor, e]

private theorem checkRaw_iff {x w : Bits} {i : LatinSquareCompletionInstance} {J : List ℕ}
    {C : Grid} (hx : bitDecode x = some i) (hw : bitDecode w = some (J, C)) :
    checkRaw x w = true ↔ Valid i J C := by
  obtain ⟨hn, hg⟩ := decode_pair_fields hx
  obtain ⟨hJ, hC⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hinput : allF inputRow (firstFrame x) (afterFrame x) = true ↔
      ∀ row ∈ i.2, row.length = i.1 ∧ ∀ a ∈ row, a ≤ i.1 := by
    refine allF_iff hg fun b row hb => ?_
    simp only [inputRow, frameCountEq_decode hb, en, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right' (allF_iff hb fun y a hy => ?_)
    have e : decodeNat y = a := Option.some.inj hy
    simp [en, e]
  have hzero : anyF (fun _ a => decide (decodeNat a = 0)) [] (firstFrame w) = true ↔ 0 ∈ J := by
    rw [anyF_iff (Q := fun a => a = 0) hJ]
    · simp
    · intro b a hb
      have e : decodeNat b = a := Option.some.inj hb
      simp [e]
  simp only [forall_and] at hinput
  simp only [checkRaw, Bool.and_eq_true, frameCountEq_decode hg, frameCountEq_decode hC,
    decide_eq_true_eq, en, hinput, hzero, Valid, WellFormed]
  refine and_congr_right' (and_congr_right' (and_congr ?_ (and_congr_right' ?_)))
  · exact allF_iff hC fun b row hb => by simp [frameCountEq_decode hb, en]
  · refine allF_iff hJ fun j a ha => ?_
    have ea : decodeNat j = a := Option.some.inj ha
    simp only [indexCheck, firstFrame_delimit, afterFrame_delimit, en, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, Bool.and_eq_true,
      successor_iff hJ, ← ea]
    refine imp_congr_right fun _ => and_congr_right' (and_congr ?_ ?_)
    · exact allF_iff hC fun b row hb => successor_iff hb j
    · refine allF_iff hJ fun c k hk => ?_
      have ek : decodeNat c = k := Option.some.inj hk
      rw [← ek]
      exact columnCheck_iff hx hC j c

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polySuccessor {j a : Bits → Bits} (hj : IsPolyTime j) (ha : IsPolyTime a) :
    IsPolyTime fun s => successor (j s) (a s) :=
  polyNatAdd hj (polyConst [true]) ha

private theorem polyColumn : IsPolyTime fun s => columnCheck (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hj := f.comp f
  have hx := (f.comp a).comp f
  have hC := ((f.comp a).comp a).comp a
  have hgiven := polyFrameAt a (polyFrameAt hj (hx.comp a))
  have hfilled := polyFrameAt a (polyFrameAt hj hC)
  have hocc : IsPolyTime fun s => occursAt (firstFrame s) (afterFrame s) :=
    polySuccessor (f.comp a) (polyFrameAt (f.comp f) a)
  exact combine Bool.or (polyNotB (polyNatLt a (hx.comp f)))
    (combine Bool.and (polyAnyF hocc (polyPack a hj) hC)
      (combine Bool.or (polyNatEq hgiven (polyConst [])) (polyNatEq hgiven hfilled)))

private theorem polyIndex : IsPolyTime fun s => indexCheck (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hJ := (f.comp a).comp f
  have hC := (f.comp a).comp a
  have hs : IsPolyTime fun s => successor (firstFrame s) (afterFrame s) := polySuccessor f a
  have hrow : IsPolyTime fun s => anyF successor (firstFrame s) (afterFrame s) :=
    polyAnyF hs f a
  exact combine Bool.or (polyNotB (polyNatLt a ((f.comp f).comp f)))
    (combine Bool.and (polyAnyF hs a hJ)
      (combine Bool.and (polyAllF (P := fun k row => anyF successor k row) hrow a hC)
        (polyAllF polyColumn (polyPack a f) hJ)))

private theorem polyCheckRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hN := hx.comp f
  have hG := hx.comp a
  have hJ := hw.comp f
  have hC := hw.comp a
  have hz := polyConst []
  have hrow : IsPolyTime fun s => inputRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq f a)
      (polyAllF (P := fun n b => !decide (decodeNat n < decodeNat b))
        (polyNotB (polyNatLt f a)) f a)
  have hinput := combine Bool.and (polyNatLt hz hN)
    (combine Bool.and (polyFrameCountEq hN hG) (polyAllF hrow hN hG))
  have hzero := polyAnyF (P := fun _ b => decide (decodeNat b = 0)) (polyNatEq a hz) hz hJ
  exact combine Bool.and hinput (combine Bool.and (polyFrameCountEq hN hC)
    (combine Bool.and (polyAllF (P := frameCountEq) (polyFrameCountEq f a) hN hC)
      (combine Bool.and hzero (polyAllF polyIndex (polyPack hx hw) hJ))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hlist := polyDecodable_list polyDecodable_nat
  have hgrid := polyDecodable_list hlist
  have hi := polyDecodable_prod polyDecodable_nat hgrid
  have hc := polyDecodable_prod hlist hgrid
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheckRaw hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The canonical certificate has cubic length -/

private theorem certificate_length {x : Bits} {i : LatinSquareCompletionInstance} {C : Grid}
    (hx : bitDecode x = some i) (h : Valid i (List.range (i.1 + 1)) C) :
    (bitEncode (List.range (i.1 + 1), C)).length ≤ 14 * (x.length + 1) ^ 3 := by
  obtain ⟨hw, hl, hr, -, hstep⟩ := h
  have hn : i.1 ≤ x.length := hw.2.1 ▸ decoded_snd_list_length_le hx
  have hJ := bounded_nat_list_encode_length_le (List.range (i.1 + 1)) (i.1 + 1)
    (by simp) (fun a ha => List.mem_range.mp ha)
  have hC := length_encode_list_le ((i.1 + 1) * (2 * (i.1 + 1) + 1)) C (by
    intro row hm
    apply bounded_nat_list_encode_length_le _ _ (by rw [hr _ hm]; omega)
    have hp := perm_symbols (hr _ hm) fun j hj =>
      (hstep j (List.mem_range.mpr (by omega)) hj).2.1 row hm
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
    exact Nat.succ_lt_succ (List.mem_range.mp hj))
  rw [hl] at hC
  change (delimit (bitEncode (List.range (i.1 + 1))) ++ bitEncode C).length ≤ _
  rw [List.length_append, length_delimit]
  calc
    _ ≤ 14 * (i.1 + 1) ^ 3 := by nlinarith [Nat.zero_le (i.1 ^ 3)]
    _ ≤ _ := by gcongr

/-- **LATIN SQUARE COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem latinSquareCompletion_mem_NP :
    latinSquareCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 14 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LatinSquareCompletionInstance) x with
  | none => simp [latinSquareCompletionDec, verify, hx]
  | some i =>
    simp only [latinSquareCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hv⟩ := valid_complete hw hf
      refine ⟨bitEncode (List.range (i.1 + 1), C), ?_, ?_⟩
      · simpa using certificate_length hx hv
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ × Grid) w with
      | none => simp [verify, hw] at hv
      | some p =>
        obtain ⟨J, C⟩ := p
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact valid_sound ((checkRaw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

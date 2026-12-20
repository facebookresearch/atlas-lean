/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Multiple sequence alignment with SP-score belongs to NP

The certificate lists the padded rows, then a square table of bitwise differences between
rows. In a row, an empty frame means a gap and the last bit of a nonempty frame is the letter.
The verifier checks the common width and recovers the input strings by omitting gaps. All-gap
columns need not be rejected: deleting them preserves the score and the recovered strings.

For scoring, each of the three symbols has its own one-hot triple. Nested lockstep checks
verify the table of XORs for all ordered pairs, including the diagonal. Each mismatch thus
contributes four set bits (two positions, two orders). Removing the two layers of framing
and counting one empty frame per four set bits gives the SP-score in unary, which can be
compared directly with the binary budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

open Cslib.Algorithms.Lean Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)

private def frames (xs : List Bits) : Bits := (xs.map delimit).flatten

private theorem parse_frames (xs : List Bits) : undelimitBlocks (frames xs) = some xs :=
  undelimitBlocks_flatten_delimit xs

private theorem unframe_frames (xs : List Bits) : unframeBits (frames xs) = xs.flatten := by
  induction xs with
  | nil => simp [frames, unframeBits]
  | cons x xs ih =>
    change unframeBits (delimit x ++ frames xs) = x ++ xs.flatten
    unfold unframeBits at ih ⊢
    simp [blocks_frame, ih]

-- A lockstep test for the graph of a function checks an entire list of claimed outputs.
private theorem check_map {P : Bits → Bits → Bits → Bool} {c : Bits} (f : Bits → Bits)
    (h : ∀ x y, P c x y = true ↔ y = f x) (xs : List Bits) (y : Bits) :
    all2 P c (frames xs) y = true ↔ y = frames (xs.map f) := by
  constructor
  · intro hp
    cases hy : undelimitBlocks y with
    | none => simp [all2, parse_frames, hy] at hp
    | some ys =>
      rw [blocks_decode_sound hy]
      suffices ys = xs.map f by rw [this]; rfl
      simp only [all2, parse_frames, hy] at hp
      clear hy
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all
      | cons x xs ih =>
        cases ys with
        | nil => simp at hp
        | cons z zs =>
          simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
            Bool.and_eq_true, h, decide_eq_true_eq] at hp
          exact congrArg₂ List.cons hp.2.1 (ih zs (by simp [hp.1, hp.2.2]))
  · rintro rfl
    rw [frames, frames, all2_frames]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, decide_eq_true_eq, h] at ih ⊢
      exact ⟨ih.1, trivial, ih.2⟩

private def symbolScan (f : Option Bool → Bits) : Bits → Bits :=
  blocks [] (fun _ => []) f

private theorem scan_symbols (f : Option Bool → Bits) (xs : List Bits) :
    symbolScan f (frames xs) = (xs.map List.getLast?).flatMap f := by
  induction xs with
  | nil => simp [symbolScan, frames]
  | cons x xs ih =>
    have hempty : x.flatMap (fun _ => ([] : Bits)) = [] := by induction x <;> simp_all
    change symbolScan f (delimit x ++ frames xs) = _
    unfold symbolScan at ih ⊢
    simp [blocks_frame, hempty, ih]

private def letter : Option Bool → Bits
  | none => []
  | some b => delimit [b]

private def oneHot : Option Bool → Bits
  | none => [true, false, false]
  | some false => [false, true, false]
  | some true => [false, false, true]

private def diff (x y : Bits) : Bits :=
  List.zipWith xor (symbolScan oneHot x) (symbolScan oneHot y)

private def table (xs : List Bits) : Bits :=
  frames (xs.map fun x => frames (xs.map (diff x)))

private def checkTable (r t : Bits) : Bool :=
  all2 (fun rows x d => all2 (fun a b z => decide (z = diff a b)) x rows d) r r t

private theorem checkTable_iff (xs : List Bits) (t : Bits) :
    checkTable (frames xs) t = true ↔ t = table xs := by
  apply check_map (fun x => frames (xs.map (diff x)))
  intro x d
  exact check_map (diff x) (fun _ _ => decide_eq_true_iff) xs d

private def tally : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [false] else [])) (fun _ => []) ()

private def half : Bits → Bits :=
  scan (fun (q : Bool) _ => (!q, if q then [false] else [])) (fun _ => []) false

private def within (b t : Bits) : Bool :=
  !frameLt b (half (half (tally (unframeBits (unframeBits t)))))

private theorem tally_eq (s : Bits) : tally s = List.replicate (s.count true) false := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold tally at ih ⊢
    cases a <;> simp [scan, List.replicate_succ, ih]

private theorem half_double (n : ℕ) :
    half (List.replicate (2 * n) false) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold half at ih ⊢
    simp [Nat.mul_succ, List.replicate_succ, scan, ih]

private theorem within_iff (b t : Bits) (z : ℤ)
    (h : ((unframeBits (unframeBits t)).count true : ℤ) = 4 * z) :
    within b t = true ↔ z ≤ (decodeNat b : ℤ) := by
  have he : (unframeBits (unframeBits t)).count true = 2 * (2 * z.toNat) := by omega
  have hr (n : ℕ) : List.replicate n false = frames (List.replicate n []) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.replicate_succ, ih]; rfl
  rw [within, tally_eq, he, half_double, half_double, hr, frameLt, parse_frames]
  simp only [List.length_replicate, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private def sameWidth (x y : Bits) : Bool := all2 (fun _ _ _ => true) [] x y

private def checkRows (r s : Bits) : Bool :=
  allF sameWidth (firstFrame r) r &&
    all2 (fun _ x y => decide (y = symbolScan letter x)) [] r s

private def verify (p : Bits × Bits) : Bool :=
  let r := firstFrame p.2
  let t := afterFrame p.2
  (bitDecode (α := MultipleSequenceAlignmentSPScoreInstance) p.1).isSome &&
    checkRows r (firstFrame p.1) && checkTable r t && within (afterFrame p.1) t

/-! ### Polynomial time -/

-- Appending a high one bit makes binary decoding injective even on noncanonical strings.
private theorem polySame {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (f s = g s) := by
  have h := polyNatEq (polyAppend hf (polyConst [true])) (polyAppend hg (polyConst [true]))
  convert h using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro he; rw [he]
  · intro he
    have hn := congrArg encodeNat he
    simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat] using hn

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hR := hW.comp hF
  have hT := hW.comp hA
  have hI : PolyDecodable MultipleSequenceAlignmentSPScoreInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat
  have hwidth : IsPolyTime fun s => sameWidth (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hF hA
  have hrows := combine Bool.and (polyAllF hwidth (hR.comp hF) hR)
    (polyAll2 (P := fun _ x y => decide (y = symbolScan letter x))
      (polySame (hA.comp hA) ((hA.comp hF).comp (polyBlocks _ _ _))) (polyConst []) hR (hX.comp hF))
  have hc : IsPolyTime (symbolScan oneHot) := polyBlocks _ _ _
  have hd : IsPolyTime fun s => diff (firstFrame s) (firstFrame (afterFrame s)) :=
    (polyPair (hF.comp hc) ((hA.comp hF).comp hc)).comp ZipXor.isPolyTime_zipWith_xor
  have ht := polyAll2 (P := fun rows x d => all2 (fun a b z => decide (z = diff a b)) x rows d)
    (polyAll2 (P := fun a b z => decide (z = diff a b)) (polySame (hA.comp hA) hd)
      (hA.comp hF) hF (hA.comp hA)) hR hR hT
  have hhalf : IsPolyTime half := polyScan _ _ _
  have htally : IsPolyTime tally := polyScan _ _ _
  have hb := polyNotB (polyFrameLt (hX.comp hA)
    (((((hT.comp hu).comp hu).comp htally).comp hhalf).comp hhalf))
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (hI _ hX) hrows) ht)
    hb) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Counting mismatches -/

variable {k : ℕ}

private def row (A : MSAlignment k Bool) (i : Fin k) := A.map fun c => c i

private theorem pair_count (A : MSAlignment k Bool) (i j : Fin k) :
    ((List.zipWith xor ((row A i).flatMap oneHot) ((row A j).flatMap oneHot)).count true : ℤ) =
      2 * (A.map fun c => columnScore unitScore 1 (c i, c j)).sum := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    simp only [row, List.map_cons, List.flatMap_cons, List.sum_cons] at ih ⊢
    generalize c i = a, c j = b
    match a, b with
    | none, none | none, some false | none, some true
    | some false, none | some false, some false | some false, some true
    | some true, none | some true, some false | some true, some true =>
      simp [oneHot, columnScore, unitScore] at ih ⊢
      omega

private theorem all_pairs (A : MSAlignment k Bool) :
    (∑ i, ∑ j, (A.map fun c => columnScore unitScore 1 (c i, c j)).sum) =
      2 * msaScore unitScore 1 A := by
  let f := fun p : Fin k × Fin k => (A.map fun c => columnScore unitScore 1 (c p.1, c p.2)).sum
  let g := fun p : Fin k × Fin k => if p.1 < p.2 then f p else 0
  have h : msaScore unitScore 1 A = ∑ p, g p := by
    rw [msaScore_eq_sum_induced, pairFinset, Finset.sum_filter]
    simp only [alignmentScore_inducedPair, f, g]
  have hs : ∀ a b : Option Bool, columnScore unitScore 1 (a, b) =
      columnScore unitScore 1 (b, a) := by decide
  have hz : ∀ a : Option Bool, columnScore unitScore 1 (a, a) = 0 := by decide
  rw [h, two_mul]
  change (∑ i, ∑ j, f (i, j)) = _
  conv_rhs => rhs; rw [← (Equiv.prodComm _ _).sum_comp g]
  rw [← Fintype.sum_prod_type f, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [g, hij, not_lt.mpr hij.le]
  · simp [g, f, hz]
  · simp [g, f, hji, not_lt.mpr hji.le, hs]

private theorem flatten_frames (xss : List (List Bits)) :
    (xss.map frames).flatten = frames xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons]
    simp [frames]

private theorem table_count (R : Fin k → Bits) (A : MSAlignment k Bool)
    (h : ∀ i, symbolScan oneHot (R i) = (row A i).flatMap oneHot) :
    ((unframeBits (unframeBits (table (List.ofFn R)))).count true : ℤ) =
      4 * msaScore unitScore 1 A := by
  have ht (xs : List Bits) : unframeBits (unframeBits (table xs)) =
      (xs.map fun x => xs.map (diff x)).flatten.flatten := by
    have hf := flatten_frames (xs.map fun x => xs.map (diff x))
    simp only [List.map_map, Function.comp_def] at hf
    rw [table, unframe_frames, hf, unframe_frames]
  rw [ht, List.count_flatten, List.map_flatten, List.sum_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Nat.cast_sum, diff, h, pair_count]
  simp_rw [← Finset.mul_sum]
  rw [all_pairs]
  ring

/-! ### Recovering the alignment -/

private theorem letters_eq (s : List (Option Bool)) :
    s.flatMap letter = bitEncode (s.filterMap id) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons, ih]
    cases a <;> rfl

private theorem checkRows_iff (xs : List Bits) (s : Bits) :
    checkRows (frames xs) s = true ↔
      (∃ n, ∀ x ∈ xs, ∃ cells : List Bits, x = frames cells ∧ cells.length = n) ∧
        s = frames (xs.map (symbolScan letter)) := by
  rw [checkRows, Bool.and_eq_true, check_map (symbolScan letter) (fun _ _ => decide_eq_true_iff),
    allF, parse_frames]
  apply and_congr_left'
  rw [List.all_eq_true]
  constructor
  · intro h
    refine ⟨((undelimitBlocks (firstFrame (frames xs))).getD []).length, fun x hx => ?_⟩
    have hw := h x hx
    unfold sameWidth all2 at hw
    split at hw
    · rename_i a b ha hb
      rw [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨b, blocks_decode_sound hb, by rw [ha]; exact hw.1.symm⟩
    · contradiction
  · rintro ⟨n, h⟩ x hx
    obtain ⟨b, rfl, hb⟩ := h x hx
    cases xs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨a, rfl, ha⟩ := h z List.mem_cons_self
      change sameWidth (firstFrame (delimit (frames a) ++ frames zs)) (frames b) = true
      simp [sameWidth, firstFrame_delimit, all2, parse_frames, ha, hb]

private theorem transpose_rows (rs : Fin k → List (Option Bool)) (n : ℕ)
    (h : ∀ i, (rs i).length = n) : ∃ A : MSAlignment k Bool, ∀ i, row A i = rs i := by
  refine ⟨List.ofFn fun j : Fin n => fun i => (rs i)[j.val]'(by rw [h]; exact j.isLt), ?_⟩
  intro i
  apply List.ext_getElem (by simp [row, h])
  intros
  simp [row]

private theorem drop_gaps (A : MSAlignment k Bool) :
    ∃ B : MSAlignment k Bool, (∀ c ∈ B, ∃ i, c i ≠ none) ∧
      (∀ i, (row B i).filterMap id = (row A i).filterMap id) ∧
      msaScore unitScore 1 B = msaScore unitScore 1 A := by
  induction A with
  | nil => exact ⟨[], by simp, fun _ => rfl, rfl⟩
  | cons c A ih =>
    obtain ⟨B, hv, hr, hs⟩ := ih
    by_cases hc : ∃ i, c i ≠ none
    · refine ⟨c :: B, List.forall_mem_cons.mpr ⟨hc, hv⟩, fun i => ?_, ?_⟩
      · change (c i :: row B i).filterMap id = (c i :: row A i).filterMap id
        simp only [List.filterMap_cons, hr]
      · simp only [msaScore, List.map_cons, List.sum_cons] at hs ⊢
        rw [hs]
    · push Not at hc
      refine ⟨B, hv, fun i => ?_, ?_⟩
      · change _ = (c i :: row A i).filterMap id
        rw [hc]
        exact hr i
      · rw [hs]
        have hz : columnSP unitScore 1 c = 0 := by simp [columnSP, hc, columnScore]
        simp [msaScore, hz]

private theorem sound {x w : Bits} {ss : List Bits} {K : ℕ}
    (hx : bitDecode x = some (ss, K)) (hv : verify (x, w) = true) :
    MultipleSequenceAlignmentSPScoreFeasible (ss, K) := by
  simp only [verify, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨-, hr⟩, ht⟩, hb⟩ := hv
  obtain ⟨hs, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = K := Option.some.inj hk
  cases h : undelimitBlocks (firstFrame w) with
  | none => simp [checkRows, allF, h] at hr
  | some xs =>
    have hw : firstFrame w = frames xs := blocks_decode_sound h
    rw [hw, checkRows_iff] at hr
    obtain ⟨⟨n, hrect⟩, hinput⟩ := hr
    have hlen : xs.length = ss.length := by
      rw [hinput] at hs
      change (undelimitBlocks _).bind (List.mapM bitDecode) = some ss at hs
      rw [parse_frames, Option.bind_some] at hs
      simpa using (List.mapM_eq_some_iff_forall₂.mp hs).length_eq
    obtain ⟨R, rfl⟩ : ∃ R : Fin ss.length → Bits, xs = List.ofFn R := by
      rw [← hlen]
      exact ⟨xs.get, (List.ofFn_get xs).symm⟩
    choose cells hc hl using fun i => hrect (R i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    obtain ⟨A, ha⟩ := transpose_rows (fun i => (cells i).map List.getLast?) n (by simp [hl])
    have hscan (f : Option Bool → Bits) (i : Fin ss.length) :
        symbolScan f (R i) = (row A i).flatMap f := by rw [hc, scan_symbols, ha]
    have hss : List.ofFn (fun i => (row A i).filterMap id) = ss := by
      rw [hinput, List.map_ofFn] at hs
      simp only [Function.comp_def, hscan, letters_eq] at hs
      rw [show List.ofFn (fun i => bitEncode ((row A i).filterMap id)) =
        (List.ofFn fun i => (row A i).filterMap id).map bitEncode from List.map_ofFn.symm] at hs
      change bitDecode (bitEncode (List.ofFn fun i => (row A i).filterMap id)) = some ss at hs
      rw [bitDecode_bitEncode] at hs
      exact Option.some.inj hs
    have he : (fun i => (row A i).filterMap id) = ss.get :=
      List.ofFn_injective (hss.trans (List.ofFn_get ss).symm)
    rw [hw, checkTable_iff] at ht
    rw [ht, within_iff _ _ _ (table_count R A (hscan oneHot)), hK] at hb
    obtain ⟨B, hB, hrow, hscore⟩ := drop_gaps A
    exact ⟨B, ⟨hB, fun i => (hrow i).trans (congrFun he i)⟩, hscore.trans_le hb⟩

/-! ### Constructing a short certificate -/

private def encodeRow (A : MSAlignment k Bool) (i : Fin k) : Bits :=
  frames ((row A i).map Option.toList)

private def certificate (A : MSAlignment k Bool) : Bits :=
  let xs := List.ofFn (encodeRow A)
  delimit (frames xs) ++ table xs

private theorem scan_encodeRow (A : MSAlignment k Bool) (i : Fin k) (f : Option Bool → Bits) :
    symbolScan f (encodeRow A i) = (row A i).flatMap f := by
  have he : List.getLast? ∘ (Option.toList (α := Bool)) = id := by
    funext a; cases a <;> rfl
  rw [encodeRow, scan_symbols, List.map_map, he, List.map_id]

private theorem unique_list {α : Type} [BitstringEncoding α]
    (hu : ∀ {b : Bits} {a : α}, bitDecode b = some a → b = bitEncode a)
    {x : Bits} {xs : List α} (h : bitDecode x = some xs) : x = bitEncode xs := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  suffices bs = xs.map bitEncode by rw [this]; rfl
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb h hm
  induction hf with
  | nil => rfl
  | cons ha _ ih => rw [List.map_cons, hu ha, ih]

private theorem complete {x : Bits} {ss : List Bits} {K : ℕ}
    (hx : bitDecode x = some (ss, K)) {A : MSAlignment ss.length Bool}
    (ha : IsMSAlignment ss.get A) (hb : msaScore unitScore 1 A ≤ (K : ℤ)) :
    verify (x, certificate A) = true := by
  obtain ⟨hs, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = K := Option.some.inj hk
  have hs' : firstFrame x = bitEncode ss := unique_list (unique_list bool_eq_of_decode) hs
  have hc := table_count (encodeRow A) A (fun i => scan_encodeRow A i oneHot)
  simp only [verify, hx, Option.isSome_some, Bool.true_and, certificate, firstFrame_delimit,
    afterFrame_delimit, Bool.and_eq_true, checkTable_iff, within_iff _ _ _ hc, hK,
    checkRows_iff]
  refine ⟨⟨⟨⟨A.length, ?_⟩, ?_⟩, trivial⟩, hb⟩
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨(row A i).map Option.toList, rfl, by simp [row]⟩
  · have hrow (i : Fin ss.length) : (row A i).filterMap id = ss.get i := ha.2 i
    rw [hs', List.map_ofFn]
    simp only [Function.comp_def, scan_encodeRow, letters_eq, hrow]
    change frames (ss.map bitEncode) = _
    rw [← List.ofFn_getElem_eq_map ss bitEncode]
    rfl

private theorem columns_le (A : MSAlignment k Bool) (h : ∀ c ∈ A, ∃ i, c i ≠ none) :
    A.length ≤ ∑ i, ((row A i).filterMap id).length := by
  induction A with
  | nil => simp
  | cons c A ih =>
    obtain ⟨⟨i, hi⟩, ht⟩ := List.forall_mem_cons.mp h
    have he (j : Fin k) : ((row (c :: A) j).filterMap id).length =
        ((row A j).filterMap id).length + if c j = none then 0 else 1 := by
      change ((c j :: row A j).filterMap id).length = _
      cases c j <;> rfl
    simp only [List.length_cons, he, Finset.sum_add_distrib]
    refine Nat.add_le_add (ih ht) ?_
    exact le_trans (by simp [hi] : 1 ≤ if c i = none then 0 else 1)
      (Finset.single_le_sum (f := fun j => if c j = none then 0 else 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem frames_le (xs : List Bits) (m : ℕ) (h : ∀ x ∈ xs, x.length ≤ m) :
    (frames xs).length ≤ xs.length * (2 * m + 1) := by
  rw [frames, List.length_flatten]
  refine le_trans (List.sum_le_length_nsmul _ (2 * m + 1) ?_) (by simp)
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  rw [length_delimit]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h x hx)) _

private theorem certificate_le {x : Bits} {ss : List Bits} {K : ℕ}
    (hx : bitDecode x = some (ss, K)) {A : MSAlignment ss.length Bool}
    (ha : IsMSAlignment ss.get A) : (certificate A).length ≤ 32 * (x.length + 1) ^ 3 := by
  have hk : ss.length ≤ x.length := decoded_fst_list_length_le hx
  have hn : A.length ≤ x.length := by
    obtain ⟨p, r, he, hp, -⟩ := decoded_pair_parts hx
    have hb := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hp
    have hl := columns_le A ha.1
    have hr (i : Fin ss.length) : (row A i).filterMap id = ss.get i := ha.2 i
    rw [← List.ofFn_getElem_eq_map ss List.length, List.sum_ofFn] at hb
    simp only [hr] at hl
    exact (hl.trans hb).trans (by rw [he, List.length_append, length_delimit]; omega)
  let xs := List.ofFn (encodeRow A)
  have hs : xs.length ≤ x.length := by simpa [xs] using hk
  have hm (s : Bits) (h : s ∈ xs) : s.length ≤ 3 * x.length := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    unfold encodeRow
    refine le_trans (frames_le _ 1 ?_) ?_
    · intro b hb
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
      cases a <;> simp
    · simp only [List.length_map, row]; omega
  have hd (s : Bits) (h : s ∈ xs) (t : Bits) : (diff s t).length ≤ 3 * x.length := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    rw [diff, List.length_zipWith, scan_encodeRow]
    apply le_trans (min_le_left _ _)
    rw [List.length_flatMap]
    refine le_trans (List.sum_le_length_nsmul _ 3 ?_) ?_
    · intro b hb
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
      match a with
      | none | some true | some false => decide
    · simp only [List.length_map, row, smul_eq_mul]; omega
  have hr := (frames_le xs _ hm).trans (Nat.mul_le_mul_right _ hs)
  have ht : (table xs).length ≤ x.length * (2 * (x.length * (2 * (3 * x.length) + 1)) + 1) := by
    unfold table
    refine le_trans (frames_le _ (x.length * (2 * (3 * x.length) + 1)) ?_)
      (Nat.mul_le_mul_right _ (by simpa only [List.length_map] using hs))
    intro d hd'
    obtain ⟨s, h, rfl⟩ := List.mem_map.mp hd'
    refine le_trans (frames_le _ (3 * x.length) ?_) (Nat.mul_le_mul_right _ (by
      simpa only [List.length_map] using hs))
    intro y hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    exact hd _ h t
  change (delimit (frames xs) ++ table xs).length ≤ _
  rw [List.length_append, length_delimit]
  ring_nf at hr ht ⊢
  omega

/-- **MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleSequenceAlignmentSPScore_mem_NP :
    multipleSequenceAlignmentSPScoreDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultipleSequenceAlignmentSPScoreInstance) x with
  | none => simp [multipleSequenceAlignmentSPScoreDec, hx, verify]
  | some i =>
    obtain ⟨ss, K⟩ := i
    simp only [multipleSequenceAlignmentSPScoreDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, A, ha, hb⟩
      exact ⟨certificate A, by simpa using certificate_le hx ha, complete hx ha hb⟩
    · rintro ⟨w, -, hv⟩
      exact ⟨trivial, sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

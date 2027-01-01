/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSuccessorSeed
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Circular block minimization belongs to NP

The certificate gives the column permutation and the permuted rows. Two nested lockstep checks
verify every proposed bit. A finite-state scan of each row remembers its first and most recent
bits, emitting one mark per transition from one to zero, including across the boundary. The
verifier compares the number of marks with the binary bound without expanding that bound.

When there are no rows the binary column count can be exponentially large. In this case the
empty certificate suffices; otherwise the first row bounds the length of the permutation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

open ConsecutiveBlockMinimization
open ConsecutiveOnesMatrixAugmentation (order isOrder isOrder_iff polyOrder)
open Cslib.Complexity.PermutationOrbitMinimum (table)
open Cslib.Complexity.PermutationSuccessorSeed (table_length_le)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Complexity.KeyTheorems.PHCollapse (Bits polyEncode polyFromRaw polyConst)
open ComplexityTheory.IsPolyTime (combine)

/-! ### The column order and the claimed matrix -/

private theorem order_eq_table {n : ℕ} (σ : Equiv.Perm (Fin n)) : order σ = table σ :=
  congrArg (fun ps : List Bits => (ps.map delimit).flatten)
    (List.map_ofFn (f := fun j => (σ j).val) (g := encodeNat)).symm

private def reorder {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Bits) :=
  List.ofFn fun j => a.getD (σ j) false

private def display {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : List Bits) : Bits :=
  ((A.map (reorder σ)).map delimit).flatten

-- A test against an untyped sequence of frames: each payload must be exactly the image
-- of the corresponding decoded input. This simultaneously checks framing and length.
private theorem all2_map_iff {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) {P : Bits → Bits → Bits → Bool} {c : Bits} (f : α → Bits)
    (hP : ∀ u a, bitDecode u = some a → ∀ v, P c u v = true ↔ v = f a) (y : Bits) :
    all2 P c x y = true ↔ y = ((xs.map f).map delimit).flatten := by
  obtain ⟨us, hu, hm⟩ := Option.bind_eq_some_iff.mp hx
  have aux (vs : List Bits) : (decide (us.length = vs.length) &&
      (us.zip vs).all fun p => P c p.1 p.2) = true ↔ vs = xs.map f := by
    have h := List.mapM_eq_some_iff_forall₂.mp hm
    clear hx hu hm
    induction h generalizing vs with
    | nil => cases vs <;> simp
    | cons ha _ ih =>
      cases vs with
      | nil => simp
      | cons v vs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ih
        simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
          Bool.and_eq_true, decide_eq_true_eq, hP _ _ ha, List.map_cons, List.cons.injEq]
        rw [and_left_comm]
        exact and_congr_right' (ih vs)
  constructor
  · intro h
    cases hv : undelimitBlocks y with
    | none => simp [all2, hv] at h
    | some vs =>
      have he := (aux vs).mp (by simpa only [all2, hu, hv] using h)
      rw [blocks_decode_sound hv, he]
  · rintro rfl
    rw [all2, hu, undelimitBlocks_flatten_delimit]
    exact (aux _).mpr rfl

private def cell (row j b : Bits) : Bool :=
  (bitDecode (α := Bool) b).isSome && ((frameAt j row).headD false == b.headD false)

private def rowCheck (t a b : Bits) := all2 cell a t (bitEncode b)

private theorem rowCheck_iff {a row : Bits} (ha : bitDecode a = some row) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Bits) : rowCheck (table σ) a b = true ↔ b = reorder σ row := by
  have lookup (j : Bits) : (frameAt j a).headD false = row.getD (decodeNat j) false := by
    obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp ha
    simp only [frameAt, hp]
    have h := List.mapM_eq_some_iff_forall₂.mp hm
    clear ha hp hm
    generalize decodeNat j = k
    induction h generalizing k with
    | nil => simp
    | cons hb _ ih =>
      cases k with
      | zero => rw [List.getD_cons_zero, bool_eq_of_decode hb]; rfl
      | succ k => exact ih k
  have he (j : Bits) (k : ℕ) (hj : bitDecode j = some k) (v : Bits) :
      cell a j v = true ↔ v = [row.getD k false] := by
    rw [cell, lookup, show decodeNat j = k from Option.some.inj hj]
    match v with
    | [] => simp [decode_bool_isSome]
    | [d] => simp only [decode_bool_isSome, List.length_singleton, decide_true, Bool.true_and,
        List.headD_cons, beq_iff_eq, List.cons.injEq, and_true]; exact eq_comm
    | _ :: _ :: _ => simp [decode_bool_isSome]
  rw [rowCheck, table,
    all2_map_iff (bitDecode_bitEncode _) (fun k => [row.getD k false]) he, List.map_ofFn,
    Function.comp_def]
  have henc : bitEncode (reorder σ row) =
      ((List.ofFn fun j => [row.getD (σ j) false]).map delimit).flatten := by
    change (((reorder σ row).map bitEncode).map delimit).flatten = _
    rw [reorder, List.map_ofFn]; rfl
  rw [← henc]
  exact (Function.LeftInverse.injective unframeBits_encode).eq_iff

/-! ### Count circular block ends -/

private def mark (a b : Bool) : Bits := if a = true ∧ b = false then [true] else []

private def step : Option (Bool × Bool) → Bool → Option (Bool × Bool) × Bits
  | none, b => (some (b, b), [])
  | some (f, a), b => (some (f, b), mark a b)

private def finish : Option (Bool × Bool) → Bits
  | none => []
  | some (f, a) => mark a f

private def tally (B : Bits) := unframeBits (frameMap step finish none B)

private theorem scan_length (row : Bits) :
    (scan step finish none row).length = ∑ j ∈ Finset.range row.length,
      if row.getD j false = true ∧ row.getD (j + 1) (row.getD 0 false) = false then 1 else 0 := by
  have aux (f a : Bool) (bs : Bits) : (scan step finish (some (f, a)) bs).length =
      ∑ j ∈ Finset.range (a :: bs).length,
        if (a :: bs).getD j false = true ∧ (a :: bs).getD (j + 1) f = false then 1 else 0 := by
    induction bs generalizing a with
    | nil =>
      rw [List.length_cons, List.length_nil, Finset.sum_range_succ']
      simp [scan, finish, mark, apply_ite List.length]
    | cons b bs ih =>
      rw [scan, step, List.length_append, List.length_cons, Finset.sum_range_succ', ih b,
        Nat.add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, mark, apply_ite List.length,
        List.length_cons, List.length_nil, Nat.zero_add]
  cases row with
  | nil => simp [scan, finish]
  | cons a bs => exact aux a a bs

private theorem tally_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : List Bits) :
    (tally (display σ A)).length = ∑ r ∈ Finset.range A.length,
      (scan step finish none (reorder σ (A.getD r []))).length := by
  rw [tally, display, frameMap_frames, List.map_map]
  induction A with
  | nil => simp [unframeBits]
  | cons a A ih =>
    unfold unframeBits at ih ⊢
    rw [List.map_cons, List.flatten_cons, Function.comp_apply, blocks_frame, List.length_cons,
      Finset.sum_range_succ', Nat.add_comm]
    simp only [List.nil_append, List.append_nil, List.length_append, ih, List.getD_cons_succ,
      List.getD_cons_zero]
    simp

private theorem tally_eq (i : ConsecutiveBlockMinimizationInstance) (σ : Equiv.Perm (Fin i.1)) :
    (tally (display σ i.2.1)).length =
      ((Finset.range i.2.1.length ×ˢ Finset.range i.1).filter fun p =>
        permutedEntry i σ p.1 p.2 = true ∧ permutedEntry i σ p.1 (p.2 + 1) = false ∧
          (p.2 + 1 = i.1 → permutedEntry i σ p.1 0 = false)).card := by
  rw [tally_length, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  let row := reorder σ (i.2.1.getD r [])
  have hl : row.length = i.1 := List.length_ofFn
  have get (j : ℕ) : row.getD j false = permutedEntry i σ r j := by
    simp only [row, reorder, List.getD_eq_getElem?_getD, List.getElem?_ofFn, permutedEntry]
    split <;> rfl
  change (scan step finish none row).length = _
  rw [scan_length, hl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases h : j + 1 = i.1
  · have hend (d : Bool) : row.getD i.1 d = d := List.getD_eq_default _ _ hl.le
    simp only [← get, h, hend, true_implies, true_and]
  · have hlt : j + 1 < row.length := by omega
    simp only [← get, List.getD_eq_getElem _ _ hlt, h, false_implies, and_true]

/-! ### The verifier on raw bit strings -/

private def verify (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let A := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  let t := firstFrame q.2
  let B := afterFrame q.2
  (bitDecode (α := ConsecutiveBlockMinimizationInstance) q.1).isSome &&
    (allF frameCountEq n A && decide (decodeNat [] < decodeNat k)) &&
    ((frameCountEq [] A && q.2.isEmpty) ||
      (isOrder n t && all2 rowCheck t A B && !frameLt k (bitEncode (tally B))))

private theorem verify_iff {x : Bits} {i : ConsecutiveBlockMinimizationInstance}
    (hx : bitDecode x = some i) (w : Bits) :
    verify (x, w) = true ↔ WellFormed i ∧ ((i.2.1 = [] ∧ w = []) ∨
      ∃ σ : Equiv.Perm (Fin i.1), firstFrame w = table σ ∧
        afterFrame w = display σ i.2.1 ∧
        (tally (display σ i.2.1)).length ≤ i.2.2) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hA, hk⟩ := decode_pair_fields hr
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have hrows : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      i.2.1.all (fun row => decide (row.length = i.1)) := by
    apply allF_decode hA
    intro a row ha
    rw [frameCountEq_decode ha, en]
  have hmatrix (σ : Equiv.Perm (Fin i.1)) :
      all2 rowCheck (table σ) (firstFrame (afterFrame x)) (afterFrame w) = true ↔
        afterFrame w = display σ i.2.1 :=
    all2_map_iff hA (reorder σ) (fun _ _ ha => rowCheck_iff ha σ) _
  simp only [verify, hx, Option.isSome_some, Bool.true_and, hrows, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, show decodeNat [] = 0 from rfl, ek, WellFormed,
    Bool.or_eq_true, frameCountEq_decode hA, List.length_eq_zero_iff, List.isEmpty_iff,
    isOrder_iff en, order_eq_table, Bool.not_eq_true', frameLt_decode (bitDecode_bitEncode _),
    decide_eq_false_iff_not, not_lt]
  apply and_congr_right'
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨⟨σ, ht⟩, hB⟩, hbound⟩
    rw [ht, hmatrix] at hB
    exact ⟨σ, ht, hB, hB ▸ hbound⟩
  · rintro ⟨σ, ht, hB, hbound⟩
    rw [ht, hmatrix]
    exact ⟨⟨⟨σ, rfl⟩, hB⟩, hB.symm ▸ hbound⟩

private theorem polyVerify : IsPolyTime verify := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hn := hx.comp hf
  have hA := (hx.comp ha).comp hf
  have hk := (hx.comp ha).comp ha
  have ht := hw.comp hf
  have hB := hw.comp ha
  have hdec : PolyDecodable ConsecutiveBlockMinimizationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat)
  have hform := combine Bool.and (polyAllF (P := frameCountEq) (polyFrameCountEq hf ha) hn hA)
    (polyNatLt (polyConst []) hk)
  have hempty := combine Bool.and (polyFrameCountEq (polyConst []) hA) (hw.comp polyIsEmpty)
  have hcell : IsPolyTime fun s => cell (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyDecodable_bool _ (ha.comp ha))
      (combine (· == ·) (polyHead (polyFrameAt (ha.comp hf) hf)) (polyHead (ha.comp ha)))
  have hrow : IsPolyTime fun s => rowCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hcell (ha.comp hf) hf ((ha.comp ha).comp polyEncode)
  have htally : IsPolyTime tally := (polyFrameMap step finish none).comp hu
  have hcheck := combine Bool.and (combine Bool.and (polyOrder hn ht)
    (polyAll2 hrow ht hA hB)) (polyNotB (polyFrameLt hk ((hB.comp htally).comp polyEncode)))
  apply polyFromRaw (combine Bool.and (combine Bool.and (hdec _ hx) hform)
    (combine Bool.or hempty hcheck))
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : List Bits) :=
  delimit (table σ) ++ display σ A

private theorem short {x : Bits} {i : ConsecutiveBlockMinimizationInstance}
    (hx : bitDecode x = some i) (hf : WellFormed i) (hne : i.2.1 ≠ [])
    (σ : Equiv.Perm (Fin i.1)) :
    (certificate σ i.2.1).length ≤ 3 * (x.length * (2 * x.length + 1)) + 1 := by
  have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1 ≤ x.length := by
    obtain ⟨p, r, he, _, hr⟩ := decoded_pair_parts hx
    obtain ⟨a, k, he', hA, _⟩ := decoded_pair_parts hr
    have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hA
    have hrow : i.2.1.map List.length = i.2.1.map (fun _ => i.1) := List.map_congr_left hf.1
    rw [hrow, List.map_const', List.sum_replicate, smul_eq_mul] at hs
    have hpos := List.length_pos_iff.mpr hne
    have := (Nat.le_mul_of_pos_left i.1 hpos).trans hs
    rw [he, he', List.length_append, List.length_append, length_delimit, length_delimit]
    omega
  have ht : (table σ).length ≤ x.length * (2 * x.length + 1) :=
    (table_length_le σ).trans (Nat.mul_le_mul hn (by omega))
  have hB : (display σ i.2.1).length ≤ x.length * (2 * x.length + 1) := by
    simp only [display, List.length_flatten, List.map_map, Function.comp_def, length_delimit,
      reorder, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul hm (by omega)
  rw [certificate, List.length_append, length_delimit]
  omega

/-- **CIRCULAR BLOCK MINIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularBlockMinimization_mem_NP :
    circularBlockMinimizationDec ∈ Cslib.Complexity.NP := by
  open Polynomial in
    refine ⟨C 3 * (X * (C 2 * X + 1)) + 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConsecutiveBlockMinimizationInstance) x with
  | none => simp [circularBlockMinimizationDec, hx, verify]
  | some i =>
    simp only [circularBlockMinimizationDec, hx, decide_eq_true_eq, verify_iff hx]
    constructor
    · rintro ⟨hf, σ, hσ⟩
      by_cases h : i.2.1 = []
      · exact ⟨[], Nat.zero_le _, hf, .inl ⟨h, rfl⟩⟩
      refine ⟨certificate σ i.2.1, by simpa using short hx hf h σ, hf, .inr ⟨σ, ?_, ?_, ?_⟩⟩
      · exact firstFrame_delimit _ _
      · exact afterFrame_delimit _ _
      · rwa [tally_eq]
    · rintro ⟨w, _, hf, (⟨hempty, _⟩ | ⟨σ, _, _, hσ⟩)⟩
      · exact ⟨hf, Equiv.refl _, by simp [hempty]⟩
      · exact ⟨hf, σ, by rwa [tally_eq] at hσ⟩

end MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin

/-!
# MINIMUM SUM OF SQUARES belongs to NP

The certificate gives one part number per item. The inner loop scans the items and their
labels together, adding the sizes in one part. The outer loop visits the `K` parts, starting
its accumulator at `J` rather than zero. It stops short if the next square exceeds the
accumulator: that square alone exceeds the budget. Thus each successful addition at most
doubles the accumulator, even on malformed inputs, and the final comparison is with `2 * J`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading a partition from arbitrary certificate bits -/

-- Missing and out-of-range labels designate part zero. No certificate parser is needed.
private def label (K w : Bits) : Bits :=
  if decide (decodeNat (firstFrame w) < decodeNat K) then firstFrame w else []

private def partition {K : ℕ} (hK : 0 < K) (w : Bits) (n : ℕ) : Fin n → Fin K := fun i =>
  ⟨decodeNat (label (encodeNat K) (afterFrame^[i.val] w)), by
    simp only [label, decode_encodeNat, decide_eq_true_eq]
    split
    · assumption
    · exact hK⟩

private theorem read_label {n K : ℕ} (f : Fin n → Fin K) (i : Fin n) :
    firstFrame (afterFrame^[i.val] (bitEncode (List.ofFn fun j => (f j).val))) =
      encodeNat (f i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ]
    change firstFrame (afterFrame^[i.val] (delimit (encodeNat (f 0).val) ++
      bitEncode (List.ofFn fun j : Fin n => (f j.succ).val))) = _
    refine Fin.cases ?_ (fun j => ?_) i
    · exact firstFrame_delimit _ _
    · rw [Fin.val_succ, Function.iterate_succ_apply, afterFrame_delimit]
      exact ih (fun j => f j.succ) j

private theorem partition_encode {n K : ℕ} (hK : 0 < K) (f : Fin n → Fin K) :
    partition hK (bitEncode (List.ofFn fun j => (f j).val)) n = f := by
  ext i
  simp [partition, label, read_label, (f i).isLt]

private def mass (s : List ℕ) (K : ℕ) (w : Bits) (k : ℕ) : ℕ :=
  ∑ i : Fin s.length,
    if decodeNat (label (encodeNat K) (afterFrame^[i.val] w)) = k then s.get i else 0

private theorem total_mass_sq (s : List ℕ) {K : ℕ} (hK : 0 < K) (w : Bits) :
    ∑ k ∈ Finset.range K, mass s K w k ^ 2 = sumOfSquares s (partition hK w s.length) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => mass s K w k ^ 2)]
  simp only [sumOfSquares, Finset.sum_filter, ← Fin.val_inj, partition, mass]

/-! ### Computing the mass of one part -/

private theorem payload_size (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

private theorem add_size (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.size_le.mp (le_max_left a.size b.size)
  have hb := Nat.size_le.mp (le_max_right a.size b.size)
  omega

private def massState (c w xs : Bits) (a : ℕ) : Bits :=
  delimit c ++ (delimit w ++ (delimit xs ++ encodeNat a))

private def addItem (z : Bits) : Bits :=
  let c := firstFrame z
  let w := firstFrame (afterFrame z)
  let xs := firstFrame (afterFrame (afterFrame z))
  let a := afterFrame (afterFrame (afterFrame z))
  let item := if decide (decodeNat (label (firstFrame c) w) = decodeNat (afterFrame c))
    then firstFrame xs else []
  massState c (afterFrame w) (afterFrame xs) (decodeNat a + decodeNat item)

private theorem polyAddItem : IsPolyTime addItem := by
  have hw := polyAfterFrame.comp polyFirstFrame
  have hx := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hl := polyIte (polyNatLt (hw.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
    (hw.comp polyFirstFrame) (polyConst [])
  have hi := polyIte (polyNatEq hl (polyFirstFrame.comp polyAfterFrame))
    (hx.comp polyFirstFrame) (polyConst [])
  exact polyPack polyFirstFrame (polyPack (hw.comp polyAfterFrame)
    (polyPack (hx.comp polyAfterFrame) (polyEncodeAdd ha hi)))

-- The frame being consumed pays for any increase in the running sum's bit length.
private theorem addItem_bound (z : Bits) : (addItem z).length ≤ z.length + 5 := by
  have h₁ := length_frames z
  have h₂ := length_frames (afterFrame z)
  have h₃ := length_frames (afterFrame (afterFrame z))
  have hw := length_afterFrame_le (firstFrame (afterFrame z))
  have hx := length_frames (firstFrame (afterFrame (afterFrame z)))
  have ha := payload_size (afterFrame (afterFrame (afterFrame z)))
  have hi := payload_size (firstFrame (firstFrame (afterFrame (afterFrame z))))
  simp only [addItem, massState, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (add_size _ _) _) _) _)
  split
  · omega
  · rw [show decodeNat [] = 0 from rfl, Nat.size_zero]
    omega

private def readMass (c w xs : Bits) : Bits :=
  let z := massState c w xs 0
  afterFrame (afterFrame (afterFrame (addItem^[(bitEncode z).length + 1] z)))

private theorem polyReadMass {c w xs : Bits → Bits} (hc : IsPolyTime c) (hw : IsPolyTime w)
    (hx : IsPolyTime xs) : IsPolyTime fun z => readMass (c z) (w z) (xs z) := by
  have hi := polyAddItem.iterate 15 fun z => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := addItem_bound z
    omega
  exact ((polyPack hc (polyPack hw (polyPack hx (polyConst (encodeNat 0))))).comp hi).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem mass_run (K k : ℕ) (ps : List Bits) (w : Bits) (a t : ℕ) (ht : ps.length ≤ t) :
    afterFrame (afterFrame (afterFrame (addItem^[t]
      (massState (delimit (encodeNat K) ++ encodeNat k) w (ps.map delimit).flatten a)))) =
      encodeNat (a + mass (ps.map decodeNat) K w k) := by
  induction ps generalizing w a t with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, mass]
    induction t generalizing w with
    | zero => simp [massState]
    | succ t ih =>
      rw [Function.iterate_succ_apply]
      have h (c : Bits) : addItem (massState c w [] a) = massState c (afterFrame w) [] a := by
        simp [addItem, massState, show decodeNat [] = 0 from rfl]
      rw [h]
      exact ih _ (by simp)
  | cons p ps ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let b := if decodeNat (label (encodeNat K) w) = k then decodeNat p else 0
      have h (xs : Bits) : addItem (massState (delimit (encodeNat K) ++ encodeNat k) w
          (delimit p ++ xs) a) = massState (delimit (encodeNat K) ++ encodeNat k)
            (afterFrame w) xs (a + b) := by
        simp only [addItem, massState, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
          decide_eq_true_eq, b]
        split <;> rfl
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, h,
        ih _ _ _ (by simpa using ht), List.map_cons]
      unfold mass
      erw [Fin.sum_univ_succ (n := (ps.map decodeNat).length)]
      simp [b, Function.iterate_succ_apply, Nat.add_assoc]

private theorem readMass_eq {xs : Bits} {s : List ℕ} (hs : bitDecode xs = some s)
    (K k : ℕ) (w : Bits) : readMass (delimit (encodeNat K) ++ encodeNat k) w xs =
      encodeNat (mass s K w k) := by
  have hn := decoded_list_length_le hs
  rw [decode_list_nat] at hs
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
  rw [blocks_decode_sound hp] at hn ⊢
  unfold readMass
  dsimp only
  rw [mass_run _ _ _ _ _ _ (by
    simp only [List.length_map, length_bitEncode_bits, massState, List.length_append,
      length_delimit] at hn ⊢
    omega), zero_add]

/-! ### Accumulating squares, with a guard on growth -/

-- The context holds the canonical part count, the raw item list and the certificate.
private def square (c i : Bits) : Bits :=
  let b := readMass (delimit (firstFrame c) ++ i) (afterFrame (afterFrame c))
    (firstFrame (afterFrame c))
  encodeNat (decodeNat b * decodeNat b)

private def totalState (c : Bits) (k a : ℕ) : Bits :=
  delimit c ++ (delimit (encodeNat k) ++ encodeNat a)

private def addPart (z : Bits) : Bits :=
  let c := firstFrame z
  let i := firstFrame (afterFrame z)
  let a := afterFrame (afterFrame z)
  let b := square c i
  if decide (decodeNat i < decodeNat (firstFrame c)) && !(decide (decodeNat a < decodeNat b))
  then totalState c (decodeNat i + 1) (decodeNat a + decodeNat b)
  else z

private theorem polyAddPart : IsPolyTime addPart := by
  have hc := polyFirstFrame
  have hi := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hK := hc.comp polyFirstFrame
  have hdata := hc.comp polyAfterFrame
  have hm := polyReadMass (polyPack hK hi) (hdata.comp polyAfterFrame) (hdata.comp polyFirstFrame)
  have hb := polyEncodeMul hm hm
  have hnext := polyEncodeAdd hi (polyConst (encodeNat 1))
  simp only [decode_encodeNat] at hnext
  exact polyIte (combine Bool.and (polyNatLt hi hK) (polyNotB (polyNatLt ha hb)))
    (polyPack hc (polyPack hnext (polyEncodeAdd ha hb))) ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem addPart_bound (z : Bits) : (addPart z).length ≤ z.length + 9 := by
  have h₁ := length_frames z
  have h₂ := length_frames (afterFrame z)
  have hi := payload_size (firstFrame (afterFrame z))
  have ha := payload_size (afterFrame (afterFrame z))
  have hinc (i : ℕ) : (i + 1).size ≤ i.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self i
    omega
  have hsum {a b : ℕ} (h : b ≤ a) : (a + b).size ≤ a.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self a
    omega
  simp only [addPart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  split
  · next h =>
      have := hsum h.2
      have := hinc (decodeNat (firstFrame (afterFrame z)))
      simp only [totalState, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
      omega
  · omega

private def finish (K J z : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame z)) = decodeNat K) &&
    !(decide (decodeNat (encodeNat (decodeNat J + decodeNat J)) <
      decodeNat (afterFrame (afterFrame z))))

private def costCheck (c J : Bits) : Bool :=
  let z := totalState c 0 (decodeNat J)
  finish (firstFrame c) J (addPart^[(bitEncode z).length + 1] z)

private theorem polyCostCheck {c J : Bits → Bits} (hc : IsPolyTime c) (hJ : IsPolyTime J) :
    IsPolyTime fun z => costCheck (c z) (J z) := by
  have hit := polyAddPart.iterate 27 fun z => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := addPart_bound z
    omega
  have hn := polyEncodeAdd hJ (polyConst (encodeNat 0))
  simp only [decode_encodeNat, add_zero] at hn
  have hz := (polyPack hc (polyPack (polyConst (encodeNat 0)) hn)).comp hit
  have ht := hz.comp polyAfterFrame
  exact combine Bool.and (polyNatEq (ht.comp polyFirstFrame) (hc.comp polyFirstFrame))
    (polyNotB (polyNatLt (polyEncodeAdd hJ hJ) (ht.comp polyAfterFrame)))

private def subtotal (c : Bits) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, decodeNat (square c (encodeNat k))

-- After k successful steps the accumulator equals J plus the cost of the first k parts.
private theorem total_run (c J : Bits) {K : ℕ} (hK : decodeNat (firstFrame c) = K)
    (t k : ℕ) (hk : k ≤ K) (ht : K ≤ k + t) :
    finish (firstFrame c) J (addPart^[t] (totalState c k (decodeNat J + subtotal c k))) = true ↔
      subtotal c K ≤ decodeNat J := by
  induction t generalizing k with
  | zero =>
    obtain rfl : k = K := by omega
    simp [finish, totalState, hK]
  | succ t ih =>
    by_cases he : k = K
    · subst k
      rw [Function.iterate_fixed (f := addPart) (by simp [addPart, totalState, hK])]
      simp [finish, totalState, hK]
    have hlt : k < K := by omega
    have hnext : subtotal c (k + 1) = subtotal c k + decodeNat (square c (encodeNat k)) :=
      Finset.sum_range_succ _ _
    by_cases hb : decodeNat J + subtotal c k < decodeNat (square c (encodeNat k))
    · rw [Function.iterate_fixed (f := addPart) (by simp [addPart, totalState, hb])]
      have hm : subtotal c (k + 1) ≤ subtotal c K :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
      have hbad : ¬ subtotal c K ≤ decodeNat J := by omega
      simp [finish, totalState, hK, he, hbad]
    · rw [Function.iterate_succ_apply]
      have hstep : addPart (totalState c k (decodeNat J + subtotal c k)) =
          totalState c (k + 1) (decodeNat J + subtotal c (k + 1)) := by
        simp [addPart, totalState, hK, hlt, hb, hnext, add_assoc]
      rw [hstep]
      exact ih _ hlt (by omega)

private theorem costCheck_eq {xs : Bits} {s : List ℕ} (hs : bitDecode xs = some s)
    {K : ℕ} (hK : 0 < K) (hn : K ≤ s.length) (w J : Bits) :
    costCheck (delimit (encodeNat K) ++ (delimit xs ++ w)) J = true ↔
      sumOfSquares s (partition hK w s.length) ≤ decodeNat J := by
  let c := delimit (encodeNat K) ++ (delimit xs ++ w)
  have hsub : subtotal c K = sumOfSquares s (partition hK w s.length) := by
    rw [← total_mass_sq]
    simp only [subtotal, c, square, firstFrame_delimit, afterFrame_delimit,
      readMass_eq hs, decode_encodeNat, sq]
  have hf : K ≤ 0 + ((bitEncode (totalState c 0 (decodeNat J))).length + 1) := by
    have := decoded_list_length_le hs
    simp only [length_bitEncode_bits, totalState, c, List.length_append, length_delimit]
    omega
  have h := total_run c J (K := K) (by simp [c]) _ 0 (Nat.zero_le _) hf
  rw [hsub, show subtotal c 0 = 0 by simp [subtotal], add_zero] at h
  exact h

/-! ### Recognising well-formed inputs and checking the certificate -/

private def shape (xs K J : Bits) : Bool :=
  allF (fun _ b => decide (decodeNat (encodeNat 0) < decodeNat b)) [] xs &&
    decide (decodeNat (encodeNat 0) < decodeNat K) &&
    (frameLt K xs || frameCountEq K xs) && decide (decodeNat (encodeNat 0) < decodeNat J)

private theorem shape_iff {xs : Bits} {s : List ℕ} (hs : bitDecode xs = some s) (K J : Bits) :
    shape xs K J = true ↔ WellFormed (s, decodeNat K, decodeNat J) := by
  unfold shape
  rw [allF_decode (Q := fun a => decide (0 < a)) hs, frameLt_decode hs, frameCountEq_decode hs]
  · simp only [WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      decode_encodeNat, decide_eq_true_eq]
    rw [eq_comm (a := s.length), ← le_iff_lt_or_eq, and_assoc, and_assoc]
  · intro b a hb
    have he : decodeNat b = a := Option.some.inj hb
    simp [he]

private def verify (q : Bits × Bits) : Bool :=
  let xs := firstFrame q.1
  let K := firstFrame (afterFrame q.1)
  let J := afterFrame (afterFrame q.1)
  (bitDecode (α := MinimumSumOfSquaresInstance) q.1).isSome && shape xs K J &&
    costCheck (delimit (encodeNat (decodeNat K)) ++ (delimit xs ++ q.2)) J

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs := hx.comp polyFirstFrame
  have hK := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hJ := (hx.comp polyAfterFrame).comp polyAfterFrame
  have h₀ := polyConst (encodeNat 0)
  have hall := polyAllF (P := fun _ b => decide (decodeNat (encodeNat 0) < decodeNat b))
    (polyNatLt h₀ polyAfterFrame) (polyConst []) hs
  have hshape := combine Bool.and (combine Bool.and (combine Bool.and hall (polyNatLt h₀ hK))
    (combine Bool.or (polyFrameLt hK hs) (polyFrameCountEq hK hs))) (polyNatLt h₀ hJ)
  have hdecode : PolyDecodable MinimumSumOfSquaresInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hn := polyEncodeAdd hK h₀
  simp only [decode_encodeNat, add_zero] at hn
  have hc := polyCostCheck (polyPack hn (polyPack hs hw)) hJ
  apply polyFromRaw (combine Bool.and (combine Bool.and (hdecode _ hx) hshape) hc)
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, shape]

private theorem verify_iff {x : Bits} {s : List ℕ} {K J : ℕ}
    (hx : bitDecode x = some (s, K, J)) (w : Bits) :
    verify (x, w) = true ↔ ∃ h : WellFormed (s, K, J),
      sumOfSquares s (partition h.2.1 w s.length) ≤ J := by
  obtain ⟨hs, hp⟩ := decode_pair_fields hx
  obtain ⟨hk, hj⟩ := decode_pair_fields hp
  have ek : decodeNat (firstFrame (afterFrame x)) = K := Option.some.inj hk
  have ej : decodeNat (afterFrame (afterFrame x)) = J := Option.some.inj hj
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, shape_iff hs, ek, ej]
  constructor
  · rintro ⟨h, hc⟩
    rw [costCheck_eq hs h.2.1 h.2.2.1, ej] at hc
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [costCheck_eq hs h.2.1 h.2.2.1, ej]
    exact hc

/-- **MINIMUM SUM OF SQUARES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumSumOfSquares_mem_NP :
    minimumSumOfSquaresDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumSumOfSquaresInstance) x with
  | none => simp [minimumSumOfSquaresDec, verify, hx]
  | some i =>
    obtain ⟨s, K, J⟩ := i
    simp only [minimumSumOfSquaresDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, f, hf⟩
      have hn : s.length ≤ x.length := decoded_fst_list_length_le hx
      refine ⟨bitEncode (List.ofFn fun j => (f j).val), ?_, (verify_iff hx _).mpr ⟨h, ?_⟩⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_one]
        apply bounded_nat_list_encode_length_le _ _ (by simpa using hn)
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (f j).isLt.trans_le (h.2.2.1.trans hn)
      · rwa [partition_encode]
    · rintro ⟨w, -, hw⟩
      obtain ⟨h, hc⟩ := (verify_iff hx w).mp hw
      exact ⟨h, _, hc⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares

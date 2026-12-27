/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PackingIntegerProgrammingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Packing integer programming belongs to NP

The certificate has one bit per column. For both the constraints and the objective we
accumulate one plus the selected sum as an unreduced fraction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PackingIntegerProgramming

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (size_decodeNat_le)
open ResourceConstrainedScheduling (blocks_of_decode)

private abbrev Bits := List Bool
private abbrev Entry := ℕ × ℕ
private abbrev Row := List Entry

private def dot (r : Row) (w : Bits) : ℚ :=
  (r.zipWith (fun e b => ratOf e * (b.toNat : ℚ)) w).sum

private def state (r w : Bits) (a d : ℕ) : Bits :=
  delimit r ++ (delimit w ++ (delimit (encodeNat a) ++ encodeNat d))

private def step (s : Bits) : Bits :=
  let r := firstFrame s
  let w := firstFrame (afterFrame s)
  let t := afterFrame (afterFrame s)
  let a := decodeNat (firstFrame t)
  let d := decodeNat (afterFrame t)
  let p := if (firstFrame w).headD false then firstFrame (firstFrame r) else []
  let q := decodeNat (afterFrame (firstFrame r))
  if w.isEmpty then s else if decide (a < d) then s else
    state (afterFrame r) (afterFrame w) (a * q + decodeNat p * d) (d * q)

private theorem polyStep : IsPolyTime step := by
  have hi : IsPolyTime (id : Bits → Bits) :=
    polyFromRaw (f := unframeBits) (polyBlocks [] (fun b => [b]) (fun _ => [])) unframeBits_encode
  have hw := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have ha := ht.comp polyFirstFrame
  have hd := ht.comp polyAfterFrame
  have he := polyFirstFrame.comp polyFirstFrame
  have hp := polyIte (polyHead (hw.comp polyFirstFrame)) (he.comp polyFirstFrame) (polyConst [])
  have hq := he.comp polyAfterFrame
  have hn := polyEncodeAdd (polyEncodeMul ha hq) (polyEncodeMul hp hd)
  simp only [decode_encodeNat] at hn
  exact polyIte (hw.comp polyIsEmpty) hi (polyIte (polyNatLt ha hd) hi
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack (hw.comp polyAfterFrame)
      (polyPack hn (polyEncodeMul hd hq)))))

-- The offset keeps the numerator `a` at least as large as the denominator `d`.
-- Thus each field grows by at most the bit size of the consumed entry plus one.
-- On arbitrary states the guard in `step` skips the update when `a < d`.
private theorem growth (a d p q : ℕ) (h : d ≤ a) :
    (a * q + p * d).size ≤ a.size + (p.size + q.size) + 1 ∧
    (d * q).size ≤ d.size + q.size := by
  have hm (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  refine ⟨?_, hm _ _⟩
  have := Nat.size_le_size h
  have h₁ := Nat.size_le.mp ((hm a q).trans (show a.size + q.size ≤ a.size +
    (p.size + q.size) by omega))
  have h₂ := Nat.size_le.mp ((hm p d).trans (show p.size + d.size ≤ a.size +
    (p.size + q.size) by omega))
  rw [Nat.size_le, pow_succ]
  omega

private theorem stepLength (s : Bits) : (step s).length ≤ s.length + 20 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_frames (firstFrame s)
  have h₅ := length_frames (firstFrame (firstFrame s))
  have h₆ := length_afterFrame_le (firstFrame (afterFrame s))
  have ha := size_decodeNat_le (firstFrame (afterFrame (afterFrame s)))
  have hd := size_decodeNat_le (afterFrame (afterFrame (afterFrame s)))
  have hq := size_decodeNat_le (afterFrame (firstFrame (firstFrame s)))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · omega
  next h =>
    generalize hp : (if (firstFrame (firstFrame (afterFrame s))).headD false then
      firstFrame (firstFrame (firstFrame s)) else []) = p
    have hl : p.length ≤ (firstFrame (firstFrame (firstFrame s))).length := by
      rw [← hp]; split <;> simp
    have := size_decodeNat_le p
    obtain ⟨hn, hb⟩ := growth _ _ (decodeNat p) (decodeNat (afterFrame (firstFrame
      (firstFrame s)))) (le_of_not_gt h)
    simp only [state, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega

private def total (r w : Bits) : Bits :=
  let s := state r w 1 1
  afterFrame (afterFrame (step^[(bitEncode s).length + 1] s))

private theorem polyTotal {r w : Bits → Bits} (hr : IsPolyTime r) (hw : IsPolyTime w) :
    IsPolyTime fun s => total (r s) (w s) := by
  have hi := polyPack hr (polyPack hw (polyConst (delimit (encodeNat 1) ++ encodeNat 1)))
  have hl := polyStep.iterate 60 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := stepLength s
    omega
  exact ((hi.comp hl).comp polyAfterFrame).comp polyAfterFrame

private def value (t : Bits) := (decodeNat (firstFrame t) : ℚ) / decodeNat (afterFrame t)

private theorem run {rs : List Bits} {r : Row}
    (hr : List.Forall₂ (fun b e => bitDecode b = some e) rs r)
    (w : Bits) (hw : r.length = w.length) (hq : ∀ e ∈ r, 0 < e.2)
    (a d k : ℕ) (hd : 0 < d) (ha : d ≤ a) (hk : w.length ≤ k) :
    let s := state (rs.map delimit).flatten (bitEncode w) a d
    let t := afterFrame (afterFrame (step^[k] s))
    0 < decodeNat (afterFrame t) ∧ value t = (a : ℚ) / d + dot r w := by
  induction hr generalizing w a d k with
  | nil =>
    have hw' : w = [] := List.length_eq_zero_iff.mp hw.symm
    subst w
    dsimp only
    have he : bitEncode ([] : Bits) = [] := rfl
    rw [Function.iterate_fixed (f := step) (by simp [step, state, he])]
    simp [state, value, hd, dot]
  | @cons b e rs r he _ ih =>
    cases w with
    | nil => simp at hw
    | cons x w =>
      cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨hp, ht⟩ := decode_pair_fields he
        obtain ⟨hpos, hrest⟩ := List.forall_mem_cons.mp hq
        let a' := a * e.2 + e.1 * x.toNat * d
        have hstep : step (state (delimit b ++ (rs.map delimit).flatten)
            (bitEncode (x :: w)) a d) =
            state (rs.map delimit).flatten (bitEncode w) a' (d * e.2) := by
          have hx : bitEncode (x :: w) = delimit [x] ++ bitEncode w := rfl
          have hempty : (delimit [x] ++ bitEncode w).isEmpty = false := rfl
          cases x <;> simp [step, state, hx, hempty, not_lt.mpr ha, Option.some.inj hp,
            Option.some.inj ht, a', show decodeNat [] = 0 from rfl]
        simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, hstep]
        obtain ⟨h₁, h₂⟩ := ih w (by simpa using hw) hrest a' (d * e.2) k (Nat.mul_pos hd hpos)
          ((Nat.mul_le_mul_right _ ha).trans (Nat.le_add_right _ _)) (by simpa using hk)
        refine ⟨h₁, h₂.trans ?_⟩
        simp only [dot, List.zipWith_cons_cons, List.sum_cons, ratOf, a', Nat.cast_add,
          Nat.cast_mul, ← add_assoc]
        congr 1
        field_simp

private theorem total_spec {b : Bits} {r : Row} (hr : bitDecode b = some r)
    (w : Bits) (hw : r.length = w.length) (hq : ∀ e ∈ r, 0 < e.2) :
    0 < decodeNat (afterFrame (total b (bitEncode w))) ∧
      value (total b (bitEncode w)) = 1 + dot r w := by
  obtain ⟨rs, rfl, h⟩ := blocks_of_decode hr
  unfold total
  simpa only [Nat.cast_one, div_one] using run h w hw hq 1 1
    ((bitEncode (state (rs.map delimit).flatten (bitEncode w) 1 1)).length + 1)
    Nat.one_pos le_rfl (by
      simp only [length_bitEncode_bits, state, List.length_append, length_delimit]
      omega)

/-! ### Testing a row or the objective -/

private def entryOK (_ p _ : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame p)) && !decide (decodeNat (afterFrame p) <
    decodeNat (firstFrame p))

private def test (upper : Bool) (w r b : Bits) : Bool :=
  let t := total r w
  let y := decodeNat (firstFrame b)
  let z := decodeNat (afterFrame b)
  let l := decodeNat (firstFrame t) * z
  let u := (z + y) * decodeNat (afterFrame t)
  all2 entryOK [] r w && decide (0 < z) && !decide (y < z) &&
    (if upper then decide (l ≤ u) else decide (u ≤ l))

private def valid (upper : Bool) (w : Bits) (r : Row) (b : Entry) : Prop :=
  (r.length = w.length ∧ ∀ e ∈ r, 0 < e.2 ∧ e.1 ≤ e.2) ∧
    (0 < b.2 ∧ b.2 ≤ b.1) ∧
    (if upper then dot r w ≤ ratOf b else ratOf b ≤ dot r w)

private theorem polyTest (upper : Bool) {w r b : Bits → Bits}
    (hw : IsPolyTime w) (hr : IsPolyTime r) (hb : IsPolyTime b) :
    IsPolyTime fun s => test upper (w s) (r s) (b s) := by
  have hp := polyAfterFrame.comp polyFirstFrame
  have he : IsPolyTime fun s => entryOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatLt (polyConst []) (hp.comp polyAfterFrame))
      (polyNotB (polyNatLt (hp.comp polyAfterFrame) (hp.comp polyFirstFrame)))
  have hy := hb.comp polyFirstFrame
  have hz := hb.comp polyAfterFrame
  have ht := polyTotal hr hw
  have ha := ht.comp polyFirstFrame
  have hd := ht.comp polyAfterFrame
  have hc := combine Bool.and (combine Bool.and (polyAll2 he (polyConst []) hr hw)
    (polyNatLt (polyConst []) hz)) (polyNotB (polyNatLt hy hz))
  cases upper
  · have h := polyNatMulLe (polyEncodeAdd hz hy) hd ha hz
    simp only [decode_encodeNat] at h
    exact combine Bool.and hc h
  · have h := polyNatMulLe ha hz (polyEncodeAdd hz hy) hd
    simp only [decode_encodeNat] at h
    exact combine Bool.and hc h

private theorem entries_iff {r : Row} {s : Bits} (hr : bitDecode s = some r) (w : Bits) :
    all2 entryOK [] s (bitEncode w) = true ↔
      r.length = w.length ∧ ∀ e ∈ r, 0 < e.2 ∧ e.1 ≤ e.2 := by
  rw [all2_decode (Q := fun e _ => decide (0 < e.2 ∧ e.1 ≤ e.2)) hr (bitDecode_bitEncode w)
    (fun p _ e _ h _ => by
      obtain ⟨hy, hz⟩ := decode_pair_fields h
      rw [Bool.eq_iff_iff]
      simp [entryOK, Option.some.inj hy, Option.some.inj hz]), Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hl => ?_
  conv_rhs => rw [← List.map_fst_zip hl.le]
  simp only [List.all_eq_true, decide_eq_true_eq, List.forall_mem_map]

private theorem test_iff (upper : Bool) {s z : Bits} {r : Row} {b : Entry}
    (hr : bitDecode s = some r) (hb : bitDecode z = some b) (w : Bits) :
    test upper (bitEncode w) s z = true ↔ valid upper w r b := by
  obtain ⟨hy, hz⟩ := decode_pair_fields hb
  simp only [test, valid, Bool.and_eq_true, entries_iff hr, Option.some.inj hy,
    Option.some.inj hz, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, and_assoc]
  refine and_congr_right fun hl => and_congr_right fun he => and_congr_right fun hp =>
    and_congr_right fun _ => ?_
  obtain ⟨hd, hv⟩ := total_spec hr w hl fun e h => (he e h).1
  have hd' : (0 : ℚ) < decodeNat (afterFrame (total s (bitEncode w))) := by exact_mod_cast hd
  have hp' : (0 : ℚ) < b.2 := by exact_mod_cast hp
  have hrat : 1 + ratOf b = ((b.2 : ℚ) + b.1) / b.2 := by
    rw [add_div, div_self hp'.ne']; rfl
  unfold value at hv
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;>
    rw [← add_le_add_iff_left (1 : ℚ), ← hv, hrat, div_le_div_iff₀ (by assumption)
      (by assumption)] <;> norm_cast

private def verify (p : Bits × Bits) : Bool :=
  let a := firstFrame p.1
  let b := firstFrame (afterFrame p.1)
  let c := firstFrame (afterFrame (afterFrame p.1))
  let k := afterFrame (afterFrame (afterFrame p.1))
  let w := bitEncode p.2
  (bitDecode (α := PackingIntegerProgrammingInstance) p.1).isSome &&
    test false w c (delimit k ++ encodeNat 1) && all2 (test true) w a b

private theorem polyVerify : IsPolyTime verify := by
  have hx := polyFirstFrame.comp (show IsPolyTime unframeBits from polyBlocks _ _ _)
  have ha := hx.comp polyFirstFrame
  have hb := (hx.comp polyAfterFrame).comp polyFirstFrame
  have ht := (hx.comp polyAfterFrame).comp polyAfterFrame
  have he := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hr := polyDecodable_list he
  have hi := polyDecodable_prod (polyDecodable_list hr)
    (polyDecodable_prod hr (polyDecodable_prod hr polyDecodable_nat))
  have hc := polyTest false polyAfterFrame (ht.comp polyFirstFrame)
    (polyPack (ht.comp polyAfterFrame) (polyConst (encodeNat 1)))
  have hrow := polyTest true polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (hi _ hx) hc) (polyAll2 hrow polyAfterFrame ha hb)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, hp, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_iff {x : Bits} {i : PackingIntegerProgrammingInstance}
    (hx : bitDecode x = some i) (w : Bits) : verify (x, w) = true ↔
      valid false w i.2.2.1 (i.2.2.2, 1) ∧ List.Forall₂ (valid true w) i.1 i.2.1 := by
  classical
  obtain ⟨ha, ht⟩ := decode_pair_fields hx
  obtain ⟨hb, ht'⟩ := decode_pair_fields ht
  obtain ⟨hc, hk⟩ := decode_pair_fields ht'
  have h1 : bitDecode (α := Entry) (delimit (afterFrame (afterFrame (afterFrame x))) ++
      encodeNat 1) = some (i.2.2.2, 1) := by
    change (match undelimit _ with
      | none => none
      | some (p, q) => some (decodeNat p, decodeNat q)) = _
    simp only [undelimit_delimit, decode_encodeNat, Option.some.inj hk]
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, test_iff false hc h1]
  refine and_congr_right fun _ => ?_
  rw [all2_decode (Q := fun r b => decide (valid true w r b)) ha hb (fun _ _ _ _ hr hz => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, test_iff true hr hz]), List.forall₂_iff_zip,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [Prod.forall, decide_eq_true_eq]

/-! ### Relating the certificate to the finite vector -/

private theorem dot_eq {n : ℕ} {w : Bits} {x : Fin n → ℕ} (hw : w.length = n)
    (hx : ∀ j : Fin n, (w.getD j false).toNat = x j) {r : Row} (hr : r.length = n) :
    dot r w = ∑ j : Fin n, ratOf (r.getD j (0, 1)) * x j := by
  rw [dot, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hr, hw]
  · intro i _ hi
    have hin : i < n := by simpa using hi
    rw [List.getElem_zipWith, List.getElem_ofFn, ← hx]
    simp only [List.getD_eq_getElem _ _ (show i < r.length by omega),
      List.getD_eq_getElem _ _ (show i < w.length by omega)]

private theorem vector_iff {s : Bits} {i : PackingIntegerProgrammingInstance}
    (hs : bitDecode s = some i) {w : Bits} {x : Fin i.2.2.1.length → ℕ}
    (hw : w.length = i.2.2.1.length) (hx : ∀ j, (w.getD j.val false).toNat = x j) :
    verify (s, w) = true ↔ WellFormed i ∧
      (∀ r : Fin i.1.length,
        ∑ j : Fin i.2.2.1.length, ratOf ((i.1.get r).getD j (0, 1)) * x j ≤
          ratOf (i.2.1.getD r (1, 1))) ∧
      (i.2.2.2 : ℚ) ≤ ∑ j, ratOf (i.2.2.1.get j) * x j := by
  have hc : dot i.2.2.1 w = ∑ j, ratOf (i.2.2.1.get j) * x j := by
    rw [dot_eq hw hx rfl]
    exact Finset.sum_congr rfl fun j _ => by rw [List.getD_eq_getElem _ _ j.isLt]; rfl
  rw [verify_iff hs]
  simp only [valid, Bool.false_eq_true, ↓reduceIte, hw, hc, ratOf, Nat.cast_one, div_one,
    Nat.one_pos, true_and, List.forall₂_iff_get, WellFormed, List.forall_mem_iff_get]
  constructor
  · rintro ⟨⟨hc', hk, hobj⟩, hl, h⟩
    refine ⟨⟨fun j => (h j.val j.isLt (hl ▸ j.isLt)).1, hl.symm, fun j =>
      (h j.val (hl.symm ▸ j.isLt) j.isLt).2.1, hc', hk⟩, fun j => ?_, hobj⟩
    have hb : j.val < i.2.1.length := hl ▸ j.isLt
    obtain ⟨⟨hr, _⟩, _, hv⟩ := h j.val j.isLt hb
    rw [dot_eq hw hx hr] at hv
    rw [List.getD_eq_getElem _ _ hb]
    exact hv
  · rintro ⟨⟨ha, hl, hb, hc', hk⟩, h, hobj⟩
    refine ⟨⟨hc', hk, hobj⟩, hl.symm, fun j hj hj' =>
      ⟨ha ⟨j, hj⟩, hb ⟨j, hj'⟩, ?_⟩⟩
    rw [dot_eq hw hx (ha ⟨j, hj⟩).1]
    have hv := h ⟨j, hj⟩
    rw [List.getD_eq_getElem _ _ hj'] at hv
    exact hv

/-- **PACKING INTEGER PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem packingIntegerProgramming_mem_NP :
    packingIntegerProgrammingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X, verify, polyVerify, fun s => ?_⟩
  cases hs : bitDecode (α := PackingIntegerProgrammingInstance) s with
  | none => simp [packingIntegerProgrammingDec, hs, verify]
  | some i =>
    simp only [packingIntegerProgrammingDec, hs, decide_eq_true_eq, Polynomial.eval_X]
    constructor
    · rintro ⟨hi, x, hx, ha, hc⟩
      let w := List.ofFn fun j => decide (x j = 1)
      have hw : w.length = i.2.2.1.length := List.length_ofFn
      have he (j : Fin i.2.2.1.length) : (w.getD j false).toNat = x j := by
        rw [List.getD_eq_getElem _ _ (by rw [hw]; exact j.isLt), List.getElem_ofFn]
        have : x j = 0 ∨ x j = 1 := by have := hx j; omega
        rcases this with h | h <;> simp [h]
      have hl := decoded_fst_list_length_le (decode_pair_fields (decode_pair_fields hs).2).2
      refine ⟨w, ?_, (vector_iff hs hw he).mpr ⟨hi, ha, hc⟩⟩
      exact hw.le.trans (hl.trans ((length_afterFrame_le _).trans (length_afterFrame_le s)))
    · rintro ⟨w, -, hv⟩
      have hw := ((verify_iff hs w).mp hv).1.1.1.symm
      let x := fun j : Fin i.2.2.1.length => (w.getD j false).toNat
      obtain ⟨hi, ha, hc⟩ := (vector_iff hs (x := x) hw (fun _ => rfl)).mp hv
      refine ⟨hi, x, fun j => ?_, ha, hc⟩
      unfold x
      cases w.getD j false <;> decide

end MetaMathlibExt.Complexity.NPComplete.PackingIntegerProgramming

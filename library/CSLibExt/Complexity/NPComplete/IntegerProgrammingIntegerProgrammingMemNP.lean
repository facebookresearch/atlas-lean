/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegerProgrammingDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# INTEGER PROGRAMMING belongs to NP

Split signed coordinates into nonnegative parts and add a slack variable for each inequality.
Along the segment from zero to a minimum-sum solution, rounding down gives points whose row
sums lie in a fixed box. Two points with equal row sums would shorten the solution. Counting
the box bounds the binary length of the coordinates. The verifier checks the signed dot
products with binary arithmetic.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF

private theorem small_nonneg_solution {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (A : ρ → ι → ℤ) (b : ρ → ℤ) (C : ℕ)
    (hA : ∀ r i, |A r i| ≤ (C : ℤ)) (hb : ∀ r, |b r| ≤ (C : ℤ))
    (feas : ∃ x : ι → ℕ, ∀ r, ∑ i, A r i * (x i : ℤ) = b r) :
    ∃ x : ι → ℕ, (∀ r, ∑ i, A r i * (x i : ℤ) = b r) ∧
      ∀ i, x i ≤ (2 * ((Fintype.card ι + 1) * C) + 1) ^ Fintype.card ρ := by
  classical
  let P (s : ℕ) := ∃ x : ι → ℕ, (∀ r, ∑ i, A r i * (x i : ℤ) = b r) ∧ ∑ i, x i = s
  have hex : ∃ s, P s := by
    obtain ⟨x, hx⟩ := feas
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hmin⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun j => ?_⟩
  let T := x j
  let K := (Fintype.card ι + 1) * C
  change T ≤ (2 * K + 1) ^ Fintype.card ρ
  by_contra! hbig
  have hT : 0 < T := by omega
  have hTz : (0 : ℤ) < T := by exact_mod_cast hT
  -- At coordinate j the rounded point is exactly t. In every row, division with
  -- remainder expresses its row sum as t/T times b plus a bounded rounding error.
  let v (t : Fin (T + 1)) (i : ι) := t.val * x i / T
  let S (t : Fin (T + 1)) (r : ρ) := ∑ i, A r i * (v t i : ℤ)
  have bound (t : Fin (T + 1)) (r : ρ) : |S t r| ≤ (K : ℤ) := by
    let rem (i : ι) := t.val * x i % T
    have he (i : ι) : (T : ℤ) * (v t i : ℤ) + rem i = (t.val : ℤ) * x i := by
      exact_mod_cast Nat.div_add_mod (t.val * x i) T
    have heq : (T : ℤ) * S t r + ∑ i, A r i * (rem i : ℤ) = t.val * b r := by
      dsimp only [S]
      rw [← hx r, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      linear_combination A r i * he i
    have hh : |∑ i, A r i * (rem i : ℤ)| ≤ Fintype.card ι * ((C : ℤ) * T) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans (Finset.sum_le_sum (g := fun _ => (C : ℤ) * T) ?_)
      · simp
      · intro i _
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        apply mul_le_mul (hA r i) _ (by positivity) (by positivity)
        exact_mod_cast (Nat.mod_lt (t.val * x i) hT).le
    have ht : (t.val : ℤ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    have hmain := calc
      (T : ℤ) * |S t r| = |(T : ℤ) * S t r| := by rw [abs_mul, abs_of_pos hTz]
      _ = |(t.val : ℤ) * b r - ∑ i, A r i * (rem i : ℤ)| := by congr 1; omega
      _ ≤ |(t.val : ℤ) * b r| + |∑ i, A r i * (rem i : ℤ)| := abs_sub _ _
      _ ≤ (T : ℤ) * C + Fintype.card ι * ((C : ℤ) * T) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact add_le_add (mul_le_mul ht (hb r) (abs_nonneg _) (by positivity)) hh
    dsimp [K]
    nlinarith
  let code (t : Fin (T + 1)) (r : ρ) : Fin (2 * K + 1) :=
    ⟨(S t r + K).toNat, by have := abs_le.mp (bound t r); omega⟩
  obtain ⟨t, u, htu, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (f := code) (by
    simp only [Fintype.card_fin, Fintype.card_fun]; omega)
  wlog hlt : t < u generalizing t u
  · exact this u t htu.symm hc.symm (lt_of_le_of_ne (le_of_not_gt hlt) htu.symm)
  have hs (r : ρ) : S t r = S u r := by
    have e := congrArg Fin.val (congrFun hc r)
    change (S t r + K).toNat = (S u r + K).toNat at e
    have := abs_le.mp (bound t r)
    have := abs_le.mp (bound u r)
    omega
  have hv (i : ι) : v t i ≤ v u i :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (show t.val ≤ u.val from hlt.le))
  have hu (i : ι) : v u i ≤ x i := by
    calc
      _ ≤ T * x i / T :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ u.isLt))
      _ = _ := Nat.mul_div_cancel_left _ hT
  -- Remove the difference of these two rounded points. Its row sums vanish, and
  -- it is positive at j and lies between zero and x in every coordinate.
  let z (i : ι) := x i - v u i + v t i
  have hz (r : ρ) : ∑ i, A r i * (z i : ℤ) = b r := by
    simp only [z, Nat.cast_add, Nat.cast_sub (hu _), mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hx]
    change b r - S u r + S t r = b r
    rw [hs]; ring
  have hj (t : Fin (T + 1)) : v t j = t.val := Nat.mul_div_cancel _ hT
  have hsum : ∑ i, z i < ∑ i, x i := by
    apply Finset.sum_lt_sum
    · intro i _
      dsimp [z]
      have := hv i
      have := hu i
      omega
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      dsimp only [z]
      rw [hj, hj]
      have := Nat.le_of_lt_succ u.isLt
      change t.val < u.val at hlt
      change u.val ≤ x j at this
      omega
  have := Nat.find_min' hex (show P (∑ i, z i) from ⟨z, hz, rfl⟩)
  omega

private abbrev Bits := List Bool
private abbrev Coord := ℕ × ℕ
private abbrev Row := List Coord × Coord

private def coordField (negative : Bool) (s : Bits) : Bits :=
  if negative then afterFrame s else firstFrame s

private def part (negative : Bool) (a : Coord) : ℕ := if negative then a.2 else a.1

private theorem polyFieldOf (neg : Bool) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => coordField neg (f s) := by
  cases neg
  · exact hf.comp polyFirstFrame
  · exact hf.comp polyAfterFrame

private theorem field_spec (neg : Bool) {s : Bits} {a : Coord} (h : bitDecode s = some a) :
    decodeNat (coordField neg s) = part neg a := by
  obtain ⟨hp, hn⟩ := decode_pair_fields h
  cases neg
  · exact Option.some.inj hp
  · exact Option.some.inj hn

private theorem field_length (neg : Bool) (s : Bits) : (coordField neg s).length ≤ s.length := by
  have := length_frames s
  cases neg <;> simp only [coordField, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem decoded_size (s : Bits) : (decodeNat s).size ≤ s.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le s

private def pack (x y : Bits) := delimit x ++ y

private def dotStep (p q : Bool) (s : Bits) : Bits :=
  let x := firstFrame s
  let y := firstFrame (afterFrame s)
  let z := afterFrame (afterFrame s)
  pack (afterFrame x) (pack (afterFrame y) (encodeNat (decodeNat z +
    decodeNat (coordField p (firstFrame x)) * decodeNat (coordField q (firstFrame y)))))

private theorem polyDotStep (p q : Bool) : IsPolyTime (dotStep p q) := by
  have hx := polyFirstFrame
  have hy := polyAfterFrame.comp polyFirstFrame
  have hz := polyAfterFrame.comp polyAfterFrame
  have hp := polyEncodeMul (polyFieldOf p (hx.comp polyFirstFrame))
    (polyFieldOf q (hy.comp polyFirstFrame))
  have h := polyPack (hx.comp polyAfterFrame) (polyPack (hy.comp polyAfterFrame)
    (polyEncodeAdd hz hp))
  unfold dotStep pack
  simpa only [Function.comp_def, decode_encodeNat] using h

private theorem mul_add_size (a b c : ℕ) : (c + a * b).size ≤ c.size + a.size + b.size + 1 := by
  have hc : c < 2 ^ (c.size + a.size + b.size) :=
    (Nat.lt_size_self c).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : a * b ≤ 2 ^ (c.size + a.size + b.size) := calc
    a * b ≤ 2 ^ a.size * 2 ^ b.size := Nat.mul_le_mul (Nat.lt_size_self a).le
      (Nat.lt_size_self b).le
    _ = 2 ^ (a.size + b.size) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.size_le, pow_succ]
  omega

private theorem step_length (p q : Bool) (s : Bits) : (dotStep p q s).length ≤ s.length + 6 := by
  let x := firstFrame s
  let y := firstFrame (afterFrame s)
  let z := afterFrame (afterFrame s)
  let a := coordField p (firstFrame x)
  let b := coordField q (firstFrame y)
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames x
  have h₄ := length_frames y
  have h₅ := field_length p (firstFrame x)
  have h₆ := field_length q (firstFrame y)
  have h := mul_add_size (decodeNat a) (decodeNat b) (decodeNat z)
  have ha := decoded_size a
  have hb := decoded_size b
  have hz := decoded_size z
  change (pack (afterFrame x) (pack (afterFrame y)
    (encodeNat (decodeNat z + decodeNat a * decodeNat b)))).length ≤ _
  simp only [pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  dsimp only [a, b, x, y, z] at *
  omega

private def unsigned (p q : Bool) (xs ys : List Coord) : ℕ :=
  (List.zipWith (fun a b => part p a * part q b) xs ys).sum

private def dotBits (p q : Bool) (x y : Bits) : Bits :=
  let s := pack x (pack y (encodeNat 0))
  afterFrame (afterFrame ((dotStep p q)^[(bitEncode s).length + 1] s))

private theorem polyDotBits (p q : Bool) {x y : Bits → Bits} (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => dotBits p q (x s) (y s) := by
  have h := (polyDotStep p q).iterate 18 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_length p q s
    omega
  exact (((polyPack hx (polyPack hy (polyConst (encodeNat 0)))).comp h).comp
    polyAfterFrame).comp polyAfterFrame

private abbrev frames (xs : List Bits) := (xs.map delimit).flatten

private theorem dot_run (p q : Bool) {us vs : List Bits} {xs ys : List Coord}
    (hu : List.Forall₂ (fun u x => bitDecode u = some x) us xs)
    (hv : List.Forall₂ (fun v y => bitDecode v = some y) vs ys)
    (hl : xs.length = ys.length) (k : ℕ) (hk : xs.length ≤ k) (a : ℕ) :
    afterFrame (afterFrame ((dotStep p q)^[k]
      (pack (frames us) (pack (frames vs) (encodeNat a))))) =
      encodeNat (a + unsigned p q xs ys) := by
  induction hu generalizing vs ys k a with
  | nil =>
    cases hv with
    | nil =>
      have he : dotStep p q (pack [] (pack [] (encodeNat a))) =
          pack [] (pack [] (encodeNat a)) := by
        have hf : firstFrame [] = [] := rfl
        have ht : afterFrame [] = [] := rfl
        cases p <;> cases q <;> simp [dotStep, pack, coordField, hf, ht, decode_encodeNat,
          show decodeNat [] = 0 from rfl]
      change afterFrame (afterFrame ((dotStep p q)^[k] (pack [] (pack [] (encodeNat a))))) = _
      rw [Function.iterate_fixed he]
      simp [pack, unsigned]
    | cons => simp at hl
  | @cons u x us xs hu _ ih =>
    cases hv with
    | nil => simp at hl
    | @cons v y vs ys hv ht =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        simp only [frames, List.map_cons, List.flatten_cons, dotStep, pack, firstFrame_delimit,
          afterFrame_delimit, decode_encodeNat, field_spec p hu, field_spec q hv]
        have hrec := ih ht (by simpa using hl) k (by simpa using hk) (a + part p x * part q y)
        change afterFrame (afterFrame ((dotStep p q)^[k] (pack (frames us) (pack (frames vs)
          (encodeNat (a + part p x * part q y)))))) = _
        rw [hrec]
        simp [unsigned, Nat.add_assoc]

private theorem list_frames {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) : ∃ us, s = frames us ∧
      List.Forall₂ (fun u x => bitDecode u = some x) us xs := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨us, hu, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨us, blocks_decode_sound hu, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem dotBits_spec (p q : Bool) {x y : Bits} {xs ys : List Coord}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) (hl : xs.length = ys.length) :
    decodeNat (dotBits p q x y) = unsigned p q xs ys := by
  obtain ⟨us, rfl, hu⟩ := list_frames hx
  obtain ⟨vs, rfl, hv⟩ := list_frames hy
  unfold dotBits
  rw [dot_run p q hu hv hl _ (by
    have := decoded_list_length_le hx
    simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
    omega)]
  simp [decode_encodeNat]

private theorem signed_dot (xs ys : List Coord) :
    dot xs (ys.map toInt) =
      (unsigned false false xs ys : ℤ) + unsigned true true xs ys -
        unsigned false true xs ys - unsigned true false xs ys := by
  induction xs generalizing ys with
  | nil => simp [dot, unsigned]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dot, unsigned]
    | cons b ys =>
      have h := ih ys
      simp [dot, unsigned, part, toInt] at h ⊢
      linarith only [h, show
        ((a.1 : ℤ) - a.2) * ((b.1 : ℤ) - b.2) =
          a.1 * (b.1 : ℤ) + a.2 * (b.2 : ℤ) - a.1 * (b.2 : ℤ) - a.2 * (b.1 : ℤ) by ring]

-- Compare the positive and negative contributions after moving the bound to the left.
private def sideTotal (neg : Bool) (x y b : Bits) :=
  encodeNat (decodeNat (coordField (!neg) b) +
    (decodeNat (dotBits false neg x y) + decodeNat (dotBits true (!neg) x y)))

private theorem polySide (neg : Bool) {x y b : Bits → Bits}
    (hx : IsPolyTime x) (hy : IsPolyTime y) (hb : IsPolyTime b) :
    IsPolyTime fun s => sideTotal neg (x s) (y s) (b s) := by
  have h := polyEncodeAdd (polyFieldOf (!neg) hb)
    (polyEncodeAdd (polyDotBits false neg hx hy) (polyDotBits true (!neg) hx hy))
  simpa only [sideTotal, decode_encodeNat] using h

private def rowOK (objective : Bool) (d y r : Bits) : Bool :=
  let lo := sideTotal objective (firstFrame r) y (afterFrame r)
  let hi := sideTotal (!objective) (firstFrame r) y (afterFrame r)
  frameCountEq d (firstFrame r) && !(decide (decodeNat hi < decodeNat lo))

private theorem polyRow (obj : Bool) {d y r : Bits → Bits}
    (hd : IsPolyTime d) (hy : IsPolyTime y) (hr : IsPolyTime r) :
    IsPolyTime fun s => rowOK obj (d s) (y s) (r s) := by
  have hx := hr.comp polyFirstFrame
  have hb := hr.comp polyAfterFrame
  exact combine Bool.and (polyFrameCountEq hd hx) (polyNotB (polyNatLt
    (polySide (!obj) hx hy hb) (polySide obj hx hy hb)))

private theorem row_spec (obj : Bool) {d y r : Bits} {ys : List Coord} {a : Row}
    (hy : bitDecode y = some ys) (hr : bitDecode r = some a) (hl : ys.length = decodeNat d) :
    rowOK obj d y r = true ↔ a.1.length = decodeNat d ∧
      (if obj then toInt a.2 ≤ dot a.1 (ys.map toInt) else dot a.1 (ys.map toInt) ≤ toInt a.2) := by
  obtain ⟨hx, hb⟩ := decode_pair_fields hr
  simp only [rowOK, frameCountEq_decode hx, Bool.and_eq_true,
    decide_eq_true_eq, and_congr_right_iff]
  intro h
  have he := h.trans hl.symm
  cases obj <;> simp [sideTotal, decode_encodeNat, dotBits_spec _ _ hx hy he, field_spec _ hb,
    signed_dot, part, toInt] <;> omega

private def verify (s : Bits × Bits) : Bool :=
  let d := firstFrame s.1
  let rest := afterFrame s.1
  (bitDecode (α := IntegerProgrammingInstance) s.1).isSome &&
    (bitDecode (α := List Coord) s.2).isSome && frameCountEq d s.2 &&
    rowOK true d s.2 (afterFrame rest) &&
    allF (fun c r => rowOK false (firstFrame c) (afterFrame c) r) (pack d s.2) (firstFrame rest)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have hd := hx.comp polyFirstFrame
  have hr := hx.comp polyAfterFrame
  have hc : PolyDecodable Coord := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hv := polyDecodable_list hc
  have hI : PolyDecodable IntegerProgrammingInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hv hc)) (polyDecodable_prod hv hc))
  have ha := polyAllF (P := fun c r => rowOK false (firstFrame c) (afterFrame c) r)
    (polyRow false (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame) (polyPack hd hy) (hr.comp polyFirstFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hI _ hx) (hv _ hy)) (polyFrameCountEq hd hy)) (polyRow true hd hy (hr.comp polyAfterFrame))) ha
  refine polyFromRaw h fun ⟨x, y⟩ => ?_
  rw [show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private def Valid (i : IntegerProgrammingInstance) (ys : List Coord) : Prop :=
  WellFormed i ∧ ys.length = i.1 ∧ (∀ p ∈ i.2.1, dot p.1 (ys.map toInt) ≤ toInt p.2) ∧
    toInt i.2.2.2 ≤ dot i.2.2.1 (ys.map toInt)

private theorem verify_spec {s w : Bits} {i : IntegerProgrammingInstance} {ys : List Coord}
    (hs : bitDecode s = some i) (hw : bitDecode w = some ys) :
    verify (s, w) = true ↔ Valid i ys := by
  classical
  obtain ⟨hd, hr⟩ := decode_pair_fields hs
  obtain ⟨hrows, hobj⟩ := decode_pair_fields hr
  have hm : decodeNat (firstFrame s) = i.1 := Option.some.inj hd
  simp only [verify, hs, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    frameCountEq_decode hw, decide_eq_true_eq, hm]
  by_cases hl : ys.length = i.1
  · have hl' := hl.trans hm.symm
    rw [row_spec true hw hobj hl', allF_decode (Q := fun p : Row =>
      decide (p.1.length = i.1 ∧ dot p.1 (ys.map toInt) ≤ toInt p.2)) hrows]
    · simp [Valid, WellFormed, hm, hl, forall_and, and_assoc, and_left_comm, and_comm]
    · intro b a hb
      apply Bool.eq_iff_iff.mpr
      simp [pack, row_spec false hw hb hl', hm]
  · simp [hl, Valid]

-- A raw encoding of the input may use a noncanonical representation of a natural.
private def Fits {α : Type} [BitstringEncoding α] (N : ℕ) (a : α) :=
  ∃ s : Bits, bitDecode s = some a ∧ s.length ≤ N

private theorem Fits.left {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {N : ℕ} {a : α × β} (h : Fits N a) : Fits N a.1 := by
  obtain ⟨s, hs, hN⟩ := h
  exact ⟨_, (decode_pair_fields hs).1, (field_length false s).trans hN⟩

private theorem Fits.right {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {N : ℕ} {a : α × β} (h : Fits N a) : Fits N a.2 := by
  obtain ⟨s, hs, hN⟩ := h
  exact ⟨_, (decode_pair_fields hs).2, (length_afterFrame_le s).trans hN⟩

private theorem Fits.length_le {α : Type} [BitstringEncoding α] {N : ℕ} {xs : List α}
    (h : Fits N xs) : xs.length ≤ N := by
  obtain ⟨s, hs, hN⟩ := h
  exact (decoded_list_length_le hs).trans hN

private theorem Fits.elem {α : Type} [BitstringEncoding α] {N : ℕ} {xs : List α}
    (h : Fits N xs) {a : α} (ha : a ∈ xs) : Fits N a := by
  obtain ⟨s, hs, hn⟩ := h
  obtain ⟨us, rfl, hu⟩ := list_frames hs
  clear hs
  induction hu with
  | nil => simp at ha
  | @cons u x us xs hx _ ih =>
    simp only [frames, List.map_cons, List.flatten_cons, length_delimit,
      List.length_append] at hn
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨u, hx, by omega⟩
    · exact ih ha (by dsimp [frames]; omega)

private theorem Fits.nat_lt {N a : ℕ} (h : Fits N a) : a < 2 ^ (N + 1) := by
  obtain ⟨s, hs, hn⟩ := h
  have he : decodeNat s = a := Option.some.inj hs
  apply Nat.size_le.mp
  have hsize := decoded_size s
  rw [he] at hsize
  omega

private theorem Fits.coeff {N : ℕ} {a : Coord} (h : Fits N a) :
    |toInt a| ≤ ((2 ^ (N + 1) : ℕ) : ℤ) := by
  have := h.left.nat_lt
  have := h.right.nat_lt
  rw [abs_le, toInt]
  omega

private theorem small_inequalities {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (A : ρ → ι → ℤ) (b : ρ → ℤ) (C : ℕ) (hC : 1 ≤ C)
    (hA : ∀ r i, |A r i| ≤ (C : ℤ)) (hb : ∀ r, |b r| ≤ (C : ℤ))
    (y : ι → ℤ) (hy : ∀ r, ∑ i, A r i * y i ≤ b r) :
    ∃ z : ι → Coord, (∀ r, ∑ i, A r i * toInt (z i) ≤ b r) ∧
      ∀ i, ∀ k : Bool, part k (z i) ≤
        (2 * ((Fintype.card ι + Fintype.card ι + Fintype.card ρ + 1) * C) + 1) ^
          Fintype.card ρ := by
  classical
  let M (r : ρ) : (ι ⊕ ι) ⊕ ρ → ℤ :=
    Sum.elim (Sum.elim (A r) (fun i => -A r i)) (fun s => if s = r then 1 else 0)
  have hm (r j) : |M r j| ≤ (C : ℤ) := by
    rcases j with (i | i) | s
    · exact hA r i
    · simpa [M] using hA r i
    · by_cases e : s = r
      · simpa [M, e] using (show (1 : ℤ) ≤ C by exact_mod_cast hC)
      · simp [M, e]
  have eqn (r : ρ) (x : (ι ⊕ ι) ⊕ ρ → ℕ) :
      ∑ j, M r j * (x j : ℤ) =
        (∑ i, A r i * toInt (x (.inl (.inl i)), x (.inl (.inr i)))) + x (.inr r) := by
    simp [M, Fintype.sum_sum_type, toInt, mul_add, Finset.sum_add_distrib, ite_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  let x : (ι ⊕ ι) ⊕ ρ → ℕ := Sum.elim (Sum.elim (fun i => (y i).toNat)
    (fun i => (-y i).toNat)) (fun r => (b r - ∑ i, A r i * y i).toNat)
  have hx (r : ρ) : ∑ j, M r j * (x j : ℤ) = b r := by
    rw [eqn]
    simp only [x, Sum.elim_inl, Sum.elim_inr, toInt, Int.toNat_sub_toNat_neg,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hy r))]
    omega
  obtain ⟨w, hw, hsmall⟩ := small_nonneg_solution M b C hm hb ⟨x, hx⟩
  refine ⟨fun i => (w (.inl (.inl i)), w (.inl (.inr i))), fun r => ?_, fun i k => ?_⟩
  · rw [← hw r, eqn]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · cases k
    · simpa [part, Fintype.card_sum] using hsmall (.inl (.inl i))
    · simpa [part, Fintype.card_sum] using hsmall (.inl (.inr i))

private def coeff {m : ℕ} (xs : List Coord) (j : Fin m) : ℤ :=
  toInt (xs.getD j (0, 0))

private theorem dot_ofFn {m : ℕ} (xs : List Coord) (hx : xs.length = m) (y : Fin m → ℤ) :
    dot xs (List.ofFn y) = ∑ j, coeff xs j * y j := by
  rw [dot, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hx]
  · intro i hi hj
    simp [coeff, hx]

private theorem small_cert {N : ℕ} {i : IntegerProgrammingInstance} (hs : Fits N i)
    (hw : WellFormed i) (hf : IntegerProgrammingFeasible i) :
    ∃ ys, Valid i ys ∧ ∀ a ∈ ys, ∀ k : Bool, (part k a).size ≤ (4 * N + 9) * (N + 1) + 1 := by
  classical
  let ρ := Option (Fin i.2.1.length)
  let C := 2 ^ (N + 1)
  let A : ρ → Fin i.1 → ℤ
    | none, j => -coeff i.2.2.1 j
    | some r, j => coeff i.2.1[r.val].1 j
  let b : ρ → ℤ
    | none => -toInt i.2.2.2
    | some r => toInt i.2.1[r.val].2
  have bound {xs : List Coord} (hxs : Fits N xs) (hx : xs.length = i.1) (j : Fin i.1) :
      |coeff xs j| ≤ (C : ℤ) := by
    rw [coeff, List.getD_eq_getElem _ _ (hx.symm ▸ j.isLt)]
    exact (hxs.elem (List.getElem_mem ..)).coeff
  have hr (r : Fin i.2.1.length) : Fits N i.2.1[r.val] :=
    hs.right.left.elem (List.getElem_mem r.isLt)
  have hA (r : ρ) (j : Fin i.1) : |A r j| ≤ (C : ℤ) := by
    cases r with
    | none => exact (abs_neg _).le.trans (bound hs.right.right.left hw.2 j)
    | some r => exact bound (hr r).left (hw.1 _ (List.getElem_mem ..)) j
  have hb (r : ρ) : |b r| ≤ (C : ℤ) := by
    cases r with
    | none => exact (abs_neg _).le.trans hs.right.right.right.coeff
    | some r => exact (hr r).right.coeff
  have spec (y : Fin i.1 → ℤ) :
      (∀ r, ∑ j, A r j * y j ≤ b r) ↔
        (∀ p ∈ i.2.1, dot p.1 (List.ofFn y) ≤ toInt p.2) ∧
          toInt i.2.2.2 ≤ dot i.2.2.1 (List.ofFn y) := by
    constructor
    · intro h
      constructor
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [dot_ofFn _ (hw.1 _ (List.getElem_mem ..))]
        exact h (some ⟨j, hj⟩)
      · have he := h none
        simpa [A, b, neg_mul, Finset.sum_neg_distrib, dot_ofFn _ hw.2] using he
    · rintro ⟨hrows, hobj⟩ (_ | r)
      · simpa [A, b, neg_mul, Finset.sum_neg_distrib, dot_ofFn _ hw.2] using hobj
      · simpa [A, b, dot_ofFn _ (hw.1 _ (List.getElem_mem ..))] using
          hrows i.2.1[r.val] (List.getElem_mem ..)
  obtain ⟨y, hlen, hrows, hobj⟩ := hf
  let f (j : Fin i.1) := y.getD j 0
  have he : List.ofFn f = y := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hy
      simp [f, List.getElem?_eq_getElem hy]
  have hC : 0 < C := Nat.pow_pos (by decide)
  obtain ⟨z, hz, hsmall⟩ := small_inequalities A b C hC hA hb f
    ((spec f).mpr (by rw [he]; exact ⟨hrows, hobj⟩))
  refine ⟨List.ofFn z, ?_, ?_⟩
  · have hh := (spec (fun j => toInt (z j))).mp hz
    simpa [Valid, hw, List.map_ofFn, Function.comp_def] using hh
  · intro a ha k
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hm : i.1 ≤ N := hw.2 ▸ hs.right.right.left.length_le
    have hrows := hs.right.left.length_le
    have H := hsmall j k
    simp only [ρ, Fintype.card_fin, Fintype.card_option] at H
    have hn : 3 * N + 2 ≤ 2 ^ (3 * N + 2) := (Nat.lt_two_pow_self).le
    have hbase : 2 * ((i.1 + i.1 + (i.2.1.length + 1) + 1) * C) + 1 ≤ 2 ^ (4 * N + 9) := by
      have hn' : i.1 + i.1 + (i.2.1.length + 1) + 1 ≤ 2 ^ (3 * N + 2) := by omega
      have hprod := Nat.mul_le_mul_right C hn'
      change _ ≤ _ * 2 ^ (N + 1) at hprod
      rw [← pow_add] at hprod
      have he' : 4 * N + 9 = ((3 * N + 2) + (N + 1)) + 6 := by omega
      rw [he', pow_add]
      have hp : 0 < 2 ^ (3 * N + 2 + (N + 1)) := by positivity
      omega
    apply Nat.size_le.mpr
    rw [pow_succ]
    apply lt_of_le_of_lt H
    have hpow := Nat.pow_le_pow_left hbase (i.2.1.length + 1)
    rw [← pow_mul] at hpow
    have hdeg : (4 * N + 9) * (i.2.1.length + 1) ≤ (4 * N + 9) * (N + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hfin := hpow.trans (Nat.pow_le_pow_right (by decide) hdeg)
    have hpos : 0 < 2 ^ ((4 * N + 9) * (N + 1)) := by positivity
    omega

private theorem cert_length (ys : List Coord) (D : ℕ)
    (h : ∀ a ∈ ys, ∀ k : Bool, (part k a).size ≤ D) :
    (bitEncode ys).length ≤ ys.length * (6 * D + 3) := by
  induction ys with
  | nil => simp [show bitEncode ([] : List Coord) = [] from rfl]
  | cons a ys ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hp := h a List.mem_cons_self false
    have hn := h a List.mem_cons_self true
    change a.1.size ≤ D at hp
    change a.2.size ≤ D at hn
    change (delimit (delimit (bitEncode a.1) ++ bitEncode a.2) ++ bitEncode ys).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, one_mul]
    omega

/-- **INTEGER PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem integerProgramming_mem_NP :
    integerProgrammingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (6 * ((4 * Polynomial.X + 9) * (Polynomial.X + 1) + 1) + 3),
    verify, polyVerify, fun s => ?_⟩
  cases hs : bitDecode (α := IntegerProgrammingInstance) s with
  | none => simp [integerProgrammingDec, verify, hs]
  | some i =>
    simp only [integerProgrammingDec, hs, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hi : Fits s.length i := ⟨s, hs, le_rfl⟩
      obtain ⟨ys, hv, hsize⟩ := small_cert hi hw hf
      refine ⟨bitEncode ys, ?_, (verify_spec hs (bitDecode_bitEncode ys)).mpr hv⟩
      have hm : ys.length ≤ s.length := by
        rw [hv.2.1, ← hw.2]
        exact hi.right.right.left.length_le
      simpa using (cert_length ys _ hsize).trans (Nat.mul_le_mul_right _ hm)
    · rintro ⟨w, _, hv⟩
      cases h : bitDecode (α := List Coord) w with
      | none => simp [verify, h] at hv
      | some ys =>
        obtain ⟨hw, hlen, hrows, hobj⟩ := (verify_spec hs h).mp hv
        exact ⟨hw, ys.map toInt, by simpa using hlen, hrows, hobj⟩

end MetaMathlibExt.Complexity.NPComplete.IntegerProgramming

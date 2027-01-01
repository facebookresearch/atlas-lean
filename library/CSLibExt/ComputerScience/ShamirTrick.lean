/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.ShamirTrick
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Polynomial-time Shamir root extraction

`Cslib.Crypto.PublicKey.RSA.exists_polyTime_shamir_trick` uses binary arithmetic,
the Euclidean algorithm with coefficients reduced modulo the second input, and modular
exponentiation. The polynomial-time witnesses compose binary computations with iterations
on padded states. The root and unit identities follow from the algebraic Shamir identity.
-/

namespace Cslib.Crypto.PublicKey.RSA

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polyDecode polyEncode)
open Cslib.Complexity.FramedCNF
open Function

-- A decoder only needs to recover values on the image of the canonical encoding.
private class PolyRead (α : Type) [BitstringEncoding α] where
  read : Bits → α
  poly : IsPolyTime read
  read_encode : ∀ x : α, read (bitEncode x) = x

private instance instPolyReadBits : PolyRead Bits where
  read := unframeBits
  poly := polyBlocks [] (fun b => [b]) (fun _ => [])
  read_encode := unframeBits_encode

private theorem polyPairOf {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [PolyRead α] {f : α → β} {g : α → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) := by
  apply polyEncoded (polyPack ((PolyRead.poly.comp hf).comp polyEncode)
    ((PolyRead.poly.comp hg).comp polyEncode))
  intro x
  simp only [Function.comp_apply, PolyRead.read_encode]
  rfl

private instance instPolyReadNat : PolyRead ℕ where
  read := decodeNat
  poly := polyDecode (by
    simpa only [BinaryNatEncoding.bitEncode_nat, ← normalizeNat_eq_encode_decode]
      using NormalizeMachine.isPolyTime_normalizeNat)
  read_encode n := decode_encodeNat n

private instance instPolyReadBool : PolyRead Bool where
  read s := s.headD false
  poly := polyHead (polyFromRaw PolyRead.poly PolyRead.read_encode)
  read_encode b := by cases b <;> rfl

private instance instPolyReadProd {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [PolyRead α] [PolyRead β] : PolyRead (α × β) where
  read s := (PolyRead.read (firstFrame s), PolyRead.read (afterFrame s))
  poly := polyPairOf (polyFirstFrame.comp PolyRead.poly) (polyAfterFrame.comp PolyRead.poly)
  read_encode := by
    rintro ⟨a, b⟩
    change (PolyRead.read (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
      PolyRead.read (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = (a, b)
    simp [PolyRead.read_encode]

private theorem polyId {α : Type} [BitstringEncoding α] [PolyRead α] :
    IsPolyTime (id : α → α) := polyFromRaw PolyRead.poly PolyRead.read_encode

private theorem polyFst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] [PolyRead α] :
    IsPolyTime (Prod.fst : α × β → α) :=
  polyFromRaw (polyFirstFrame.comp PolyRead.poly) (by
    rintro ⟨a, b⟩
    change PolyRead.read (firstFrame (delimit (bitEncode a) ++ bitEncode b)) = a
    simp [PolyRead.read_encode])

private theorem polySnd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] [PolyRead β] :
    IsPolyTime (Prod.snd : α × β → β) :=
  polyFromRaw (polyAfterFrame.comp PolyRead.poly) (by
    rintro ⟨a, b⟩
    change PolyRead.read (afterFrame (delimit (bitEncode a) ++ bitEncode b)) = b
    simp [PolyRead.read_encode])

private theorem polyLiteral {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (b : β) :
    IsPolyTime (fun _ : α => b) :=
  polyFromRaw (polyDecode (polyConst (bitEncode b))) (by intro x; rfl)

private theorem polyIf {α β : Type} [BitstringEncoding α] [BitstringEncoding β] [PolyRead α]
    {p : α → Bool} {f g : α → β} (hp : IsPolyTime p) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if p x then f x else g x) := by
  apply polyEncoded (polyIte (PolyRead.poly.comp hp)
    ((PolyRead.poly.comp hf).comp polyEncode) ((PolyRead.poly.comp hg).comp polyEncode))
  intro x
  simp only [Function.comp_apply, PolyRead.read_encode]
  split <;> rfl

private theorem polyAdd : IsPolyTime (fun x : ℕ × ℕ => x.1 + x.2) := by
  apply polyEncoded (polyEncodeAdd polyFirstFrame polyAfterFrame)
  rintro ⟨a, b⟩
  change encodeNat (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) +
    decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b))) = encodeNat (a + b)
  simp

private theorem polyMul : IsPolyTime (fun x : ℕ × ℕ => x.1 * x.2) := by
  apply polyEncoded (polyEncodeMul polyFirstFrame polyAfterFrame)
  rintro ⟨a, b⟩
  change encodeNat (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) *
    decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b))) = encodeNat (a * b)
  simp

private theorem polyLt : IsPolyTime (fun x : ℕ × ℕ => decide (x.1 < x.2)) := by
  apply polyFromRaw (polyNatLt polyFirstFrame polyAfterFrame)
  rintro ⟨a, b⟩
  change decide (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) <
    decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b))) = decide (a < b)
  simp

private theorem polyFlatMap (f : Bool → Bits) : IsPolyTime (List.flatMap f) := by
  have h : scan (fun (_ : Unit) b => ((), f b)) (fun _ => []) () = List.flatMap f := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih]
  rw [← h]
  exact polyScan _ _ _

-- Use the second string for the width of a zero-padded register.
private def fit (a b : Bits) : Bits :=
  let zeros := b.flatMap fun _ => [false]
  List.zipWith xor (a ++ zeros) zeros

private theorem length_fit (a b : Bits) : (fit a b).length = b.length := by
  simp [fit, List.length_zipWith]

private theorem fit_of_le (a b : Bits) (h : a.length ≤ b.length) :
    fit a b = a ++ List.replicate (b.length - a.length) false := by
  have zeros (b : Bits) : (b.flatMap fun _ => [false]) = List.replicate b.length false := by
    induction b with
    | nil => rfl
    | cons c b ih => simp [List.replicate_succ, ih]
  have zip (u : Bits) (n : ℕ) :
      List.zipWith xor u (List.replicate n false) = u.take n := by
    induction n generalizing u with
    | zero => cases u <;> rfl
    | succ n ih => cases u <;> simp [List.replicate_succ, ih]
  rw [fit, zeros, zip, List.take_append, List.take_of_length_le h, List.take_replicate]
  rw [min_eq_left (Nat.sub_le _ _)]

private theorem polyFit : IsPolyTime (fun x : Bits × Bits => fit x.1 x.2) := by
  have hz : IsPolyTime (fun x : Bits × Bits => x.2.flatMap fun _ => [false]) :=
    polySnd.comp (polyFlatMap (fun _ => [false]))
  have happend : IsPolyTime (fun x : Bits × Bits => x.1 ++ x.2) := by
    apply polyFromRaw (polyAppend (polyFirstFrame.comp instPolyReadBits.poly)
      (polyAfterFrame.comp instPolyReadBits.poly))
    rintro ⟨a, b⟩
    change unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)) ++
      unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b)) = a ++ b
    simp [unframeBits_encode]
  exact (polyPairOf ((polyPairOf polyFst hz).comp happend) hz).comp
    ZipXor.isPolyTime_zipWith_xor

private def capacity {α : Type} [BitstringEncoding α] (c d : ℕ) (x : α) : Bits :=
  (bitEncode x).flatMap (fun _ => List.replicate c false) ++ List.replicate d false

@[simp] private theorem length_capacity {α : Type} [BitstringEncoding α] (c d : ℕ) (x : α) :
    (capacity c d x).length = c * (bitEncode x).length + d := by
  simp [capacity, List.length_flatMap, Nat.mul_comm]

private theorem polyCapacity {α : Type} [BitstringEncoding α] (c d : ℕ) :
    IsPolyTime (capacity c d : α → Bits) :=
  polyEncode.comp (polyAppend (polyFlatMap _) (polyConst _))

private def loop {α β : Type} [BitstringEncoding α] (c d : ℕ)
    (step : β → β) (init : α → β) (x : α) : β :=
  step^[3 * (capacity c d x).length + 1] (init x)

private theorem polyLoop {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [PolyRead α] [PolyRead β] (c d : ℕ) {step : β → β} {init : α → β}
    (hs : IsPolyTime step) (hi : IsPolyTime init)
    (bound : ∀ x k, (delimit (bitEncode (step^[k] (init x)))).length ≤ (capacity c d x).length) :
    IsPolyTime (loop c d step init) := by
  let pack (x : β) (b : Bits) := fit (delimit (bitEncode x)) b
  let unpack (s : Bits) : β := PolyRead.read (firstFrame s)
  let advance (s : Bits) := pack (step (unpack s)) s
  have hpack (x : β) (b : Bits) (h : (delimit (bitEncode x)).length ≤ b.length) :
      unpack (pack x b) = x := by
    simp [pack, unpack, fit_of_le _ _ h, PolyRead.read_encode]
  have polynomial : IsPolyTime advance :=
    (polyPairOf (((polyFirstFrame.comp PolyRead.poly).comp hs).comp
      (polyEncode.comp polyDelimit)) polyId).comp polyFit
  have run := polynomial.iterate 0 fun s => by
    simp [advance, pack, length_bitEncode_bits, length_fit]
  let start (x : α) := pack (init x) (capacity c d x)
  have polynomialStart : IsPolyTime start :=
    (polyPairOf (hi.comp (polyEncode.comp polyDelimit)) (polyCapacity c d)).comp polyFit
  have correct (x : α) (k : ℕ) :
      unpack (advance^[k] (start x)) = step^[k] (init x) ∧
        (advance^[k] (start x)).length = (capacity c d x).length := by
    induction k with
    | zero =>
      exact ⟨hpack _ _ (bound x 0), length_fit _ _⟩
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      refine ⟨?_, (length_fit _ _).trans ih.2⟩
      change unpack (pack (step (unpack (advance^[k] (start x)))) _) = step (step^[k] (init x))
      rw [ih.1]
      apply hpack
      rw [ih.2]
      simpa only [iterate_succ_apply'] using bound x (k + 1)
  convert (polynomialStart.comp run).comp (polyFirstFrame.comp
    (PolyRead.poly : IsPolyTime (PolyRead.read : Bits → β))) using 1
  funext x
  change loop c d step init x = unpack (advance^[(bitEncode (start x)).length + 1] (start x))
  have hwidth : (start x).length = (capacity c d x).length := length_fit _ _
  rw [length_bitEncode_bits, hwidth]
  exact (correct x _).1.symm

private theorem length_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p : α × β) : (bitEncode p).length = 2 * (bitEncode p.1).length +
      (bitEncode p.2).length + 1 := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  simp only [List.length_append, length_delimit]
  omega

private theorem polyHalf : IsPolyTime (fun n : ℕ => n / 2) := by
  apply polyEncoded polyTail
  intro n
  change (encodeNat n).tail = encodeNat (n / 2)
  by_cases h : n = 0
  · subst n
    rfl
  · rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons h]
    rfl

private theorem polyTopBit : IsPolyTime (fun n : ℕ => 2 ^ n.size) := by
  apply polyEncoded (polyAppend (polyFlatMap fun _ => [false]) (polyConst [true]))
  intro n
  have h (s : Bits) : (s.flatMap fun _ => [false]) ++ [true] = encodeNat (2 ^ s.length) := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      have hp : (2 : ℕ) ^ (s.length + 1) ≠ 0 := by positivity
      have hs : 2 ^ (s.length + 1) / 2 = 2 ^ s.length := by
        rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hb : 2 ^ (s.length + 1) % 2 = 0 := by simp [pow_succ]
      rw [List.length_cons, MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hp, hs, hb]
      simp [ih]
  change ((encodeNat n).flatMap fun _ => [false]) ++ [true] = encodeNat (2 ^ n.size)
  simpa only [BinaryNatEncoding.length_encodeNat] using h (encodeNat n)

-- The mask runs from the first power of two above the answer down to zero.
private def greedyStep (test : (ℕ × ℕ) × ℕ → Bool) (z : (ℕ × ℕ) × ℕ × ℕ) :
    (ℕ × ℕ) × ℕ × ℕ :=
  let (args, mask, guess) := z
  (args, mask / 2, if test (args, guess + mask) then guess + mask else guess)

private theorem polyGreedyStep {test : (ℕ × ℕ) × ℕ → Bool} (ht : IsPolyTime test) :
    IsPolyTime (greedyStep test) := by
  have hm : IsPolyTime (fun z : (ℕ × ℕ) × ℕ × ℕ => z.2.1) := polySnd.comp polyFst
  have hg : IsPolyTime (fun z : (ℕ × ℕ) × ℕ × ℕ => z.2.2) := polySnd.comp polySnd
  have hc := (polyPairOf hg hm).comp polyAdd
  exact polyPairOf polyFst (polyPairOf (hm.comp polyHalf)
    (polyIf ((polyPairOf polyFst hc).comp ht) hc hg))

private def greedyInit (x : ℕ × ℕ) : (ℕ × ℕ) × ℕ × ℕ := (x, 2 ^ x.1.size, 0)

private def greedy (test : (ℕ × ℕ) × ℕ → Bool) (x : ℕ × ℕ) : ℕ :=
  (loop 8 16 (greedyStep test) greedyInit x).2.2

private theorem greedy_invariant (test : (ℕ × ℕ) × ℕ → Bool) (x : ℕ × ℕ) (answer : ℕ)
    (ha : answer ≤ x.1) (ht : ∀ v, 0 < v → (test (x, v) = true ↔ v ≤ answer)) (k : ℕ) :
    let z := (greedyStep test)^[k] (greedyInit x)
    z.1 = x ∧ z.2.1 = 2 ^ x.1.size / 2 ^ k ∧ z.2.2 ≤ answer ∧
      answer < z.2.2 + max 1 (2 * z.2.1) := by
  induction k with
  | zero =>
    simp only [iterate_zero_apply, greedyInit, pow_zero, Nat.div_one, zero_le, zero_add,
      true_and]
    exact (lt_of_le_of_lt ha (Nat.lt_size_self _)).trans_le (by omega)
  | succ k ih =>
    rw [iterate_succ_apply']
    generalize hz : (greedyStep test)^[k] (greedyInit x) = z at ih ⊢
    rcases z with ⟨args, mask, guess⟩
    obtain ⟨hargs, hm, hg, hu⟩ := ih
    change args = x at hargs
    subst args
    dsimp only at hm hg hu
    have hmask : mask / 2 = 2 ^ x.1.size / 2 ^ (k + 1) := by
      rw [hm, Nat.div_div_eq_div_mul, pow_succ]
    by_cases h0 : mask = 0
    · rw [h0] at hmask hu ⊢
      refine ⟨rfl, hmask, ?_, ?_⟩
      · simpa [greedyStep] using hg
      · simpa [greedyStep] using hu
    have hregular : mask = 1 ∨ mask % 2 = 0 := by
      by_cases h : k ≤ x.1.size
      · have he : mask = 2 ^ (x.1.size - k) := by
          conv_rhs at hm => rw [← Nat.sub_add_cancel h, pow_add]
          simpa [Nat.mul_div_cancel _ (by positivity : 0 < 2 ^ k)] using hm
        rw [he]
        cases x.1.size - k with
        | zero => exact Or.inl rfl
        | succ d => exact Or.inr (by simp [pow_succ])
      · have hlt : 2 ^ x.1.size < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
        exact (h0 (hm.trans (Nat.div_eq_of_lt hlt))).elim
    have hupper : answer < guess + 2 * mask := by
      simpa only [max_eq_right (by omega : 1 ≤ 2 * mask)] using hu
    have hwidth : mask ≤ max 1 (2 * (mask / 2)) := by
      rcases hregular with he | he <;> omega
    have ht' := ht (guess + mask) (by omega)
    refine ⟨rfl, hmask, ?_⟩
    simp only [greedyStep]
    split
    · next h => exact ⟨ht'.mp h, by omega⟩
    · next h => exact ⟨hg, by have := mt ht'.mpr h; omega⟩

private theorem greedy_correct (test : (ℕ × ℕ) × ℕ → Bool) (x : ℕ × ℕ) (answer : ℕ)
    (ha : answer ≤ x.1) (ht : ∀ v, 0 < v → (test (x, v) = true ↔ v ≤ answer)) :
    greedy test x = answer := by
  let k := 3 * (capacity 8 16 x).length + 1
  have hlt : x.1.size < k := by
    simp [k, length_pair]
    omega
  have hh := greedy_invariant test x answer ha ht k
  have hz : 2 ^ x.1.size / 2 ^ k = 0 :=
    Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
  change ((greedyStep test)^[k] (greedyInit x)).2.2 = answer
  dsimp only at hh
  rw [hz] at hh
  omega

private theorem polyGreedy {test : (ℕ × ℕ) × ℕ → Bool} (ht : IsPolyTime test)
    (h : ∀ x, ∃ answer ≤ x.1, ∀ v, 0 < v → (test (x, v) = true ↔ v ≤ answer)) :
    IsPolyTime (greedy test) := by
  have hi : IsPolyTime greedyInit :=
    polyPairOf polyId (polyPairOf (polyFst.comp polyTopBit) (polyLiteral 0))
  refine (polyLoop 8 16 (polyGreedyStep ht) hi ?_).comp (polySnd.comp polySnd)
  intro x k
  obtain ⟨a, ha, hp⟩ := h x
  have hh := greedy_invariant test x a ha hp k
  dsimp only at hh
  generalize he : (greedyStep test)^[k] (greedyInit x) = z at hh ⊢
  rcases z with ⟨args, mask, guess⟩
  obtain ⟨hargs, hm, hg, _⟩ := hh
  change args = x at hargs
  subst args
  dsimp only at hm hg
  have hm' : mask.size ≤ x.1.size + 1 := by
    rw [hm, ← Nat.size_pow]
    exact Nat.size_le_size (Nat.div_le_self _ _)
  have hg' := Nat.size_le_size (hg.trans ha)
  simp only [length_delimit, length_pair, length_capacity, BinaryNatEncoding.length_bitEncode]
  omega

private def subTest (x : (ℕ × ℕ) × ℕ) : Bool := decide (x.2 + x.1.2 ≤ x.1.1)

private theorem subTest_spec (x : ℕ × ℕ) (v : ℕ) (hv : 0 < v) :
    subTest (x, v) = true ↔ v ≤ x.1 - x.2 := by
  simp only [subTest, decide_eq_true_eq]
  omega

private theorem polyLe : IsPolyTime (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) := by
  apply polyFromRaw (polyNotB (PolyRead.poly.comp ((polyPairOf polySnd polyFst).comp polyLt)))
  intro x
  simp only [Function.comp_apply, PolyRead.read_encode]
  by_cases h : x.1 ≤ x.2
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem polySub : IsPolyTime (fun x : ℕ × ℕ => x.1 - x.2) := by
  have ha : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) := polyFst.comp polyFst
  have hb : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) := polyFst.comp polySnd
  have htest : IsPolyTime subTest :=
    (polyPairOf ((polyPairOf polySnd hb).comp polyAdd) ha).comp polyLe
  convert polyGreedy htest (fun x => ⟨x.1 - x.2, Nat.sub_le _ _, subTest_spec x⟩) using 2 with x
  exact (greedy_correct _ _ _ (Nat.sub_le _ _) (subTest_spec x)).symm

private def divTest (x : (ℕ × ℕ) × ℕ) : Bool :=
  decide (x.1.2 ≠ 0 ∧ x.2 * x.1.2 ≤ x.1.1)

private theorem divTest_spec (x : ℕ × ℕ) (v : ℕ) (hv : 0 < v) :
    divTest (x, v) = true ↔ v ≤ x.1 / x.2 := by
  obtain ⟨a, b⟩ := x
  cases b with
  | zero => simp [divTest, Nat.ne_of_gt hv]
  | succ b => simp [divTest, Nat.le_div_iff_mul_le (Nat.succ_pos _)]

private theorem polyDiv : IsPolyTime (fun x : ℕ × ℕ => x.1 / x.2) := by
  have ha : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) := polyFst.comp polyFst
  have hb : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) := polyFst.comp polySnd
  have hn := (polyPairOf polySnd hb).comp polyMul
  have ht := (polyPairOf hn ha).comp polyLe
  have hpos := (polyPairOf (polyLiteral 0) hb).comp polyLt
  have htest : IsPolyTime divTest := by
    convert (polyIf hpos ht (polyLiteral false)) using 2 with x
    by_cases h : x.1.2 = 0 <;> simp [divTest, h, Nat.pos_iff_ne_zero]
  convert polyGreedy htest (fun x => ⟨x.1 / x.2, Nat.div_le_self _ _, divTest_spec x⟩)
    using 2 with x
  exact (greedy_correct _ _ _ (Nat.div_le_self _ _) (divTest_spec x)).symm

private theorem polyMod : IsPolyTime (fun x : ℕ × ℕ => x.1 % x.2) := by
  convert (polyPairOf polyFst ((polyPairOf polyDiv polySnd).comp polyMul)).comp polySub using 2
    with x
  simp only [Function.comp_apply]
  have h := Nat.mod_add_div x.1 x.2
  rw [Nat.mul_comm] at h
  omega

-- In the state (m, a, b, u, v), the residues u and v track the contribution
-- of the first original operand to the remainders a and b, modulo m.
private def euclidStep (z : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (m, a, b, u, v) := z
  if b = 0 then z else (m, b, a % b, v, (u + m - (a / b * v) % m) % m)

private theorem polyEqZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  convert (polyPairOf polyId (polyLiteral 0)).comp polyLe using 2 with n
  simp

private theorem polyEuclidStep : IsPolyTime euclidStep := by
  have m : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.1) := polyFst
  have a : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.1) := polySnd.comp polyFst
  have b : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2.1) := polySnd.comp (polySnd.comp polyFst)
  have u : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2.2.1) :=
    polySnd.comp (polySnd.comp (polySnd.comp polyFst))
  have v : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2.2.2) :=
    polySnd.comp (polySnd.comp (polySnd.comp polySnd))
  have ab := polyPairOf a b
  have qv := (polyPairOf (ab.comp polyDiv) v).comp polyMul
  have r := (polyPairOf ((polyPairOf u m).comp polyAdd)
    ((polyPairOf qv m).comp polyMod)).comp polySub
  have new := (polyPairOf r m).comp polyMod
  have h := polyIf (b.comp polyEqZero) polyId
    (polyPairOf m (polyPairOf b (polyPairOf (ab.comp polyMod) (polyPairOf v new))))
  convert h using 2 with z
  rcases z with ⟨m, a, b, u, v⟩
  simp [euclidStep]

private def euclidInit (x : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := (x.2, x.1, x.2, 1 % x.2, 0)

private def inverseResidue (x : ℕ × ℕ) : ℕ :=
  (loop 24 32 euclidStep euclidInit x).2.2.2.1

private theorem euclid_invariant (x : ℕ × ℕ) (k : ℕ) :
    let (m, a, b, u, v) := euclidStep^[k] (euclidInit x)
    m = x.2 ∧ a ≤ max x.1 x.2 ∧ b ≤ x.2 ∧ u ≤ x.2 + 1 ∧ v ≤ x.2 + 1 ∧
      a.gcd b = x.1.gcd x.2 ∧
      (a : ZMod x.2) = (x.1 : ZMod x.2) * (u : ZMod x.2) ∧
      (b : ZMod x.2) = (x.1 : ZMod x.2) * (v : ZMod x.2) := by
  induction k with
  | zero =>
    have hu : 1 % x.2 ≤ x.2 + 1 := (Nat.mod_le _ _).trans (by omega)
    simp [euclidInit, ZMod.natCast_mod, hu]
  | succ k ih =>
    rw [iterate_succ_apply']
    generalize he : euclidStep^[k] (euclidInit x) = z at ih ⊢
    rcases z with ⟨m, a, b, u, v⟩
    obtain ⟨rfl, ha, hb, hu, hv, hg, hau, hbv⟩ := ih
    by_cases hz : b = 0
    · have hfixed : euclidStep (x.2, a, b, u, v) = (x.2, a, b, u, v) := by
        simp [euclidStep, hz]
      rw [hfixed]
      exact ⟨rfl, ha, hb, hu, hv, hg, hau, hbv⟩
    have hbp := Nat.pos_of_ne_zero hz
    have hm : 0 < x.2 := hbp.trans_le hb
    have hmod := Nat.mod_lt (a / b * v) hm
    have hsub : (a / b * v) % x.2 ≤ u + x.2 := by omega
    simp only [euclidStep, hz, ↓reduceIte]
    refine ⟨trivial, hb.trans (le_max_right _ _), (Nat.mod_lt _ hbp).le.trans hb, hv,
      (Nat.mod_lt _ hm).le.trans (by omega), ?_, hbv, ?_⟩
    · rw [Nat.gcd_comm b, ← Nat.gcd_rec b a, Nat.gcd_comm b a, hg]
    · have hadd := congrArg (fun n : ℕ => (n : ZMod x.2)) (Nat.mod_add_div a b)
      push_cast at hadd
      have hrem := eq_sub_of_add_eq hadd
      rw [hrem, hau, hbv, ZMod.natCast_mod, Nat.cast_sub hsub, Nat.cast_add,
        ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul]
      ring

private theorem euclid_halves (z : ℕ × ℕ × ℕ × ℕ × ℕ) :
    2 * (euclidStep (euclidStep z)).2.2.1 ≤ z.2.2.1 := by
  rcases z with ⟨m, a, b, u, v⟩
  by_cases hb : b = 0
  · simp [euclidStep, hb]
  by_cases hr : a % b = 0
  · simp [euclidStep, hb, hr]
  simp only [euclidStep, hb, hr, ↓reduceIte]
  let r := a % b
  change 2 * (b % r) ≤ b
  have hp : 0 < r := Nat.pos_of_ne_zero hr
  have hlt : r < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
  have hrem : b % r ≤ r := (Nat.mod_lt b hp).le
  by_cases hs : 2 * r ≤ b
  · omega
  have h1 : 1 ≤ b / r := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have h2 : b / r < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have he : b / r = 1 := by omega
  have h := Nat.mod_add_div b r
  rw [he, Nat.mul_one] at h
  omega

private theorem euclid_stopped (x : ℕ × ℕ) (k : ℕ) (hk : 2 * x.2.size ≤ k) :
    (euclidStep^[k] (euclidInit x)).2.2.1 = 0 := by
  have h (j : ℕ) : 2 ^ j * (euclidStep^[2 * j] (euclidInit x)).2.2.1 ≤ x.2 := by
    induction j with
    | zero => simp [euclidInit]
    | succ j ih =>
      rw [Nat.mul_succ, Nat.add_comm (2 * j) 2, iterate_add_apply,
        iterate_succ_apply', iterate_one, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (euclid_halves _)).trans ih
  let z := euclidStep^[2 * x.2.size] (euclidInit x)
  have hz : z.2.2.1 = 0 := by
    by_contra hn
    have hmul := Nat.mul_le_mul_left (2 ^ x.2.size) (Nat.one_le_iff_ne_zero.mpr hn)
    rw [Nat.mul_one] at hmul
    exact (not_le_of_gt (Nat.lt_size_self x.2)) (hmul.trans (h _))
  have hfixed : euclidStep z = z := by
    rcases z with ⟨m, a, b, u, v⟩
    change b = 0 at hz
    simp [euclidStep, hz]
  conv_lhs => rw [← Nat.sub_add_cancel hk, iterate_add_apply]
  rw [iterate_fixed hfixed]
  exact hz

private theorem inverseResidue_spec (x : ℕ × ℕ) (hc : x.1.Coprime x.2) :
    (x.1 : ZMod x.2) * (inverseResidue x : ZMod x.2) = 1 := by
  let k := 3 * (capacity 24 32 x).length + 1
  have hk : 2 * x.2.size ≤ k := by
    simp [k, length_pair]
    omega
  have hh := euclid_invariant x k
  have hz := euclid_stopped x k hk
  change (x.1 : ZMod x.2) * (((euclidStep^[k] (euclidInit x)).2.2.2.1 : ℕ) : ZMod x.2) = 1
  generalize he : euclidStep^[k] (euclidInit x) = z at hh hz ⊢
  rcases z with ⟨m, a, b, u, v⟩
  obtain ⟨_, _, _, _, _, hg, hcast, _⟩ := hh
  change b = 0 at hz
  subst b
  rw [Nat.gcd_zero_right, hc.gcd_eq_one] at hg
  rw [← hcast, hg, Nat.cast_one]

private theorem polyInverseResidue : IsPolyTime inverseResidue := by
  have hm : IsPolyTime (Prod.snd : ℕ × ℕ → ℕ) := polySnd
  have hi : IsPolyTime euclidInit := polyPairOf hm (polyPairOf polyFst
    (polyPairOf hm (polyPairOf ((polyPairOf (polyLiteral 1) hm).comp polyMod) (polyLiteral 0))))
  refine (polyLoop 24 32 polyEuclidStep hi ?_).comp (polySnd.comp (polySnd.comp
    (polySnd.comp polyFst)))
  intro x k
  have hh := euclid_invariant x k
  generalize he : euclidStep^[k] (euclidInit x) = z at hh ⊢
  rcases z with ⟨m, a, b, u, v⟩
  obtain ⟨rfl, ha, hb, hu, hv, _, _, _⟩ := hh
  have ha' := Nat.size_le_size ha
  have hb' := Nat.size_le_size hb
  have hu' := Nat.size_le_size hu
  have hv' := Nat.size_le_size hv
  have hm : (x.2 + 1).size ≤ x.2.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self x.2
    omega
  have hmax : (max x.1 x.2).size ≤ x.1.size + x.2.size := by
    rcases le_total x.1 x.2 with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  simp only [length_capacity, length_delimit, length_pair, BinaryNatEncoding.length_bitEncode]
  omega

-- A power state stores the modulus, remaining exponent, base and accumulator.
private def powStep (z : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (m, n, b, a) := z
  (m, n / 2, (b * b) % m, if n % 2 = 0 then a else (a * b) % m)

private theorem polyPowStep : IsPolyTime powStep := by
  have m : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ => z.1) := polyFst
  have n : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ => z.2.1) := polySnd.comp polyFst
  have b : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.1) := polySnd.comp (polySnd.comp polyFst)
  have a : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2.2) := polySnd.comp (polySnd.comp polySnd)
  have rb := (polyPairOf ((polyPairOf b b).comp polyMul) m).comp polyMod
  have ra := (polyPairOf ((polyPairOf a b).comp polyMul) m).comp polyMod
  have even := ((polyPairOf n (polyLiteral 2)).comp polyMod).comp polyEqZero
  have h := polyPairOf m (polyPairOf (n.comp polyHalf) (polyPairOf rb (polyIf even a ra)))
  convert h using 2 with z
  rcases z with ⟨m, n, b, a⟩
  simp [powStep, Function.comp_def]

private def powInit (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let m := max 1 x.1
  (m, x.2.2, x.2.1 % m, 1 % m)

private def modPower (x : ℕ × ℕ × ℕ) : ℕ := (loop 16 32 powStep powInit x).2.2.2

private theorem pow_invariant (x : ℕ × ℕ × ℕ) (k : ℕ) :
    let (m, n, b, a) := powStep^[k] (powInit x)
    m = max 1 x.1 ∧ n = x.2.2 / 2 ^ k ∧ b < max 1 x.1 ∧ a < max 1 x.1 ∧
      (a : ZMod (max 1 x.1)) * (b : ZMod (max 1 x.1)) ^ n =
        (x.2.1 : ZMod (max 1 x.1)) ^ x.2.2 := by
  have hm : 0 < max 1 x.1 := (by decide : 0 < 1).trans_le (le_max_left _ _)
  induction k with
  | zero =>
    simp [powInit, ZMod.natCast_mod, Nat.mod_lt _ hm]
  | succ k ih =>
    rw [iterate_succ_apply']
    generalize he : powStep^[k] (powInit x) = z at ih ⊢
    rcases z with ⟨m, n, b, a⟩
    obtain ⟨rfl, hn, hb, ha, hpow⟩ := ih
    have hdiv : n / 2 = x.2.2 / 2 ^ (k + 1) := by
      rw [hn, Nat.div_div_eq_div_mul, pow_succ]
    have hsplit : (b : ZMod (max 1 x.1)) ^ n =
        (b : ZMod (max 1 x.1)) ^ (n % 2) *
          ((b : ZMod (max 1 x.1)) * b) ^ (n / 2) := by
      conv_lhs => rw [← Nat.mod_add_div n 2]
      rw [pow_add, pow_mul, pow_two]
    rw [hsplit] at hpow
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · simpa [powStep, he, hdiv, Nat.mod_lt _ hm, ha, Nat.cast_mul, ZMod.natCast_mod] using hpow
    · have hpow' : ((a : ZMod (max 1 x.1)) * b) * ((b : ZMod (max 1 x.1)) * b) ^ (n / 2) =
          (x.2.1 : ZMod (max 1 x.1)) ^ x.2.2 := by
        simpa [ho, mul_assoc] using hpow
      simpa [powStep, ho, hdiv, Nat.mod_lt _ hm, Nat.cast_mul, ZMod.natCast_mod] using hpow'

private theorem modPower_spec (N base exponent : ℕ) (hN : 0 < N) :
    (modPower (N, base, exponent) : ZMod N) = (base : ZMod N) ^ exponent := by
  let x : ℕ × ℕ × ℕ := (N, base, exponent)
  let k := 3 * (capacity 16 32 x).length + 1
  have hlen : exponent.size ≤ k := by
    simp [k, x, length_pair]
    omega
  have hdiv : exponent / 2 ^ k = 0 :=
    Nat.div_eq_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hlen))
  have hh := pow_invariant x k
  change (((powStep^[k] (powInit x)).2.2.2 : ℕ) : ZMod N) = (base : ZMod N) ^ exponent
  generalize he : powStep^[k] (powInit x) = z at hh ⊢
  rcases z with ⟨m, n, b, a⟩
  obtain ⟨_, hn, _, _, hpow⟩ := hh
  have hz : n = 0 := hn.trans hdiv
  change (a : ZMod (max 1 N)) * (b : ZMod (max 1 N)) ^ n =
    (base : ZMod (max 1 N)) ^ exponent at hpow
  rwa [hz, pow_zero, mul_one, max_eq_right (Nat.succ_le_of_lt hN)] at hpow

private theorem polyModPower : IsPolyTime modPower := by
  have m : IsPolyTime (fun x : ℕ × ℕ × ℕ => x.1) := polyFst
  have b : IsPolyTime (fun x : ℕ × ℕ × ℕ => x.2.1) := polySnd.comp polyFst
  have n : IsPolyTime (fun x : ℕ × ℕ × ℕ => x.2.2) := polySnd.comp polySnd
  have hm : IsPolyTime (fun x : ℕ × ℕ × ℕ => max 1 x.1) := by
    convert polyIf (m.comp polyEqZero) (polyLiteral 1) m using 2 with x
    by_cases h : x.1 = 0
    · simp [h]
    · simp [h, max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]
  have hi : IsPolyTime powInit :=
    polyPairOf hm (polyPairOf n (polyPairOf ((polyPairOf b hm).comp polyMod)
      ((polyPairOf (polyLiteral 1) hm).comp polyMod)))
  refine (polyLoop 16 32 polyPowStep hi ?_).comp (polySnd.comp (polySnd.comp polySnd))
  intro x k
  have hh := pow_invariant x k
  generalize he : powStep^[k] (powInit x) = z at hh ⊢
  rcases z with ⟨m, n, b, a⟩
  obtain ⟨rfl, hn, hb, ha, _⟩ := hh
  have hm : (max 1 x.1).size ≤ x.1.size + 1 := by
    rcases le_total 1 x.1 with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      change 1 ≤ x.1.size + 1
      omega
  have hn' : n.size ≤ x.2.2.size := Nat.size_le_size (hn ▸ Nat.div_le_self _ _)
  have hb' := Nat.size_le_size hb.le
  have ha' := Nat.size_le_size ha.le
  simp only [length_capacity, length_delimit, length_pair, BinaryNatEncoding.length_bitEncode]
  omega

private def coeffS (e f : ℕ) : ℕ :=
  if f = 0 then 1 else if f = 1 then 0 else inverseResidue (e, f)

private def coeffMag (e f : ℕ) : ℕ :=
  if f = 1 then 1 else e * coeffS e f / f

private def extractRoot (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × (Bool × ℕ) × ℕ :=
  let (N, e, f, w, y) := x
  let s := coeffS e f
  let mag := coeffMag e f
  let b := if f = 1 then w else inverseResidue (w, N)
  (s, (decide (f = 1), mag), (modPower (N, y, s) * modPower (N, b, mag)) % N)

private theorem polyEqOne : IsPolyTime (fun n : ℕ => decide (n = 1)) := by
  apply polyFromRaw (polyNatEq (polyId (α := Bits)) (polyConst [true]))
  intro n
  change decide (decodeNat (encodeNat n) = decodeNat [true]) = decide (n = 1)
  rw [decode_encodeNat]
  rfl

private theorem polyExtractRoot : IsPolyTime extractRoot := by
  have m : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.1) := polyFst
  have e : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.1) := polySnd.comp polyFst
  have f : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2.1) := polySnd.comp (polySnd.comp polyFst)
  have w : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2.2.1) :=
    polySnd.comp (polySnd.comp (polySnd.comp polyFst))
  have y : IsPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × ℕ => z.2.2.2.2) :=
    polySnd.comp (polySnd.comp (polySnd.comp polySnd))
  have neg := f.comp polyEqOne
  have s := polyIf (f.comp polyEqZero) (polyLiteral 1)
    (polyIf neg (polyLiteral 0) ((polyPairOf e f).comp polyInverseResidue))
  have mag := polyIf neg (polyLiteral 1)
    ((polyPairOf ((polyPairOf e s).comp polyMul) f).comp polyDiv)
  have b := polyIf neg w ((polyPairOf w m).comp polyInverseResidue)
  have p := (polyPairOf m (polyPairOf y s)).comp polyModPower
  have q := (polyPairOf m (polyPairOf b mag)).comp polyModPower
  have h := polyPairOf s (polyPairOf (polyPairOf neg mag)
    ((polyPairOf ((polyPairOf p q).comp polyMul) m).comp polyMod))
  convert h using 2 with z
  rcases z with ⟨N, e, f, w, y⟩
  simp [extractRoot, coeffS, coeffMag]

private theorem coeff_spec (e f : ℕ) (hef : e.Coprime f) :
    (e : ℤ) * coeffS e f -
      f * (if f = 1 then -(coeffMag e f : ℤ) else (coeffMag e f : ℤ)) = 1 := by
  by_cases h0 : f = 0
  · subst f
    simpa [coeffS, coeffMag] using congrArg (fun n : ℕ => (n : ℤ))
      ((Nat.coprime_zero_right e).mp hef)
  by_cases h1 : f = 1
  · subst f
    simp [coeffS, coeffMag]
  have hf : 1 < f := by omega
  have hi := inverseResidue_spec (e, f) hef
  have he : (e * inverseResidue (e, f)) % f = 1 := by
    rw [← Nat.mod_eq_of_lt hf]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa [Nat.cast_mul] using hi
  have he' := Nat.mod_add_div (e * inverseResidue (e, f)) f
  rw [he] at he'
  have hint : (1 : ℤ) + f * ((e * inverseResidue (e, f)) / f : ℕ) =
      (e : ℤ) * inverseResidue (e, f) := by exact_mod_cast he'
  simp only [coeffS, coeffMag, h0, h1, ↓reduceIte]
  omega

private theorem inverseResidue_unit {N : ℕ} [NeZero N] (w : (ZMod N)ˣ) :
    (inverseResidue ((w : ZMod N).val, N) : ZMod N) = (↑w⁻¹ : ZMod N) := by
  have hw := ZMod.natCast_zmod_val (w : ZMod N)
  have hu : IsUnit (((w : ZMod N).val : ℕ) : ZMod N) := by
    rw [hw]
    exact w.isUnit
  have hc := (ZMod.isUnit_iff_coprime _ _).mp hu
  have hi := inverseResidue_spec ((w : ZMod N).val, N) hc
  change (((w : ZMod N).val : ℕ) : ZMod N) * _ = 1 at hi
  rw [hw] at hi
  calc
    _ = (↑w⁻¹ : ZMod N) * ((w : ZMod N) *
        (inverseResidue ((w : ZMod N).val, N) : ZMod N)) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = _ := by rw [hi, mul_one]

private theorem extractRoot_cast {N : ℕ} (hN : 0 < N) (e f : ℕ)
    (w : (ZMod N)ˣ) (y : ZMod N) :
    ((extractRoot (N, e, f, (w : ZMod N).val, y.val)).2.2 : ZMod N) =
      y ^ coeffS e f * ((w ^ (-(if f = 1 then -(coeffMag e f : ℤ) else
        (coeffMag e f : ℤ))) : (ZMod N)ˣ) : ZMod N) := by
  let instLocalAuto1 : NeZero N := ⟨hN.ne'⟩
  simp only [extractRoot, ZMod.natCast_mod, Nat.cast_mul, modPower_spec _ _ _ hN,
    ZMod.natCast_zmod_val]
  by_cases hf : f = 1
  · simp [hf, zpow_natCast, Units.val_pow_eq_pow_val]
  · simp [hf, inverseResidue_unit, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]

/-- **Polynomial-time Shamir root extraction.** For a positive modulus `N`, coprime natural
exponents `e`, `f`, a unit `w` modulo `N`, and a residue `y` with `w ^ e = y ^ f`, a single
polynomial-time function computes Bézout coefficients `s : ℕ`, `t : ℤ` with `es - ft = 1`
and the canonical representative of `x = y ^ s * w ^ (-t)`. This satisfies `x ^ e = y`, and
`x` is a unit whenever `y` is. The same identities hold for every valid coefficient pair.

Inputs are `(N, e, f, w.val, y.val)`; outputs are `(s, (negative, magnitude), x.val)`.
The sign and magnitude represent `t`; natural numbers use the existing binary encoding.
Polynomial time is measured in the total encoded input length. Only `w` is inverted:
`y` need not be a unit, `s` is nonnegative, and zero exponents and negative `t` are allowed.

Sources: A. Shamir, “On the Generation of Cryptographically Strong Pseudorandom Sequences”,
ACM Transactions on Computer Systems 1(1), 1983; D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, 2023, Section 10.6.2, Theorem 10.6. -/
public theorem exists_polyTime_shamir_trick :
    ∃ extract : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × (Bool × ℕ) × ℕ,
      MetaMathlibExt.ComplexityTheory.IsPolyTime extract ∧
      ∀ (N : ℕ) (_hN : 0 < N) (e f : ℕ) (_hef : e.Coprime f)
        (w : (ZMod N)ˣ) (y : ZMod N) (_hwy : (w : ZMod N) ^ e = y ^ f),
        (let (s, (negative, magnitude), r) := extract (N, e, f, (w : ZMod N).val, y.val)
         let t : ℤ := if negative then -(magnitude : ℤ) else (magnitude : ℤ)
         (e : ℤ) * s - f * t = 1 ∧
           r < N ∧
           (r : ZMod N) = y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N) ∧
           (r : ZMod N) ^ e = y ∧
           (IsUnit y → IsUnit (r : ZMod N))) ∧
        ∀ (s : ℕ) (t : ℤ) (_hst : (e : ℤ) * s - f * t = 1),
          (y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N)) ^ e = y ∧
            (IsUnit y → IsUnit (y ^ s * ((w ^ (-t) : (ZMod N)ˣ) : ZMod N)))
    := by
  refine ⟨extractRoot, polyExtractRoot, ?_⟩
  intro N hN e f hef w y hwy
  let instLocalAuto2 : NeZero N := ⟨hN.ne'⟩
  have allPairs := (shamir_trick hef w y hwy).2
  refine ⟨?_, allPairs⟩
  have hs := coeff_spec e f hef
  have hx := extractRoot_cast hN e f w y
  have hr : (extractRoot (N, e, f, (w : ZMod N).val, y.val)).2.2 < N :=
    Nat.mod_lt _ hN
  have hroot := allPairs _ _ hs
  simp only [extractRoot, decide_eq_true_eq] at hx hr ⊢
  refine ⟨hs, hr, hx, ?_⟩
  rw [hx]
  exact hroot

end Cslib.Crypto.PublicKey.RSA

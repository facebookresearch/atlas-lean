/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.FermatFactoring
public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Program

/-! # Fermat Factoring of RSA Moduli with Close Primes and Polynomial-Time TM2

This module combines the mathematical and cryptographic analysis of `fermatFactor` from
`CSLibExt.Crypto.PublicKey.RSA.FermatFactoring` with an explicit finite-alphabet multi-stack
Turing machine (`FinTM2`) computing `fermatFactor` in time polynomial in the binary input length
$L = |\mathrm{encodeNat}(M)|$.

The machine represents natural numbers on `Bool` stacks in LSB-first binary order
(`val (b :: bs) = b.toNat + 2 * val bs`) and implements:
1. Binary addition (`addBits`) in $O(|a| + |b|)$ steps;
2. Binary subtraction and comparison (`subBits`) in $O(|a| + |b|)$ steps;
3. Shift-and-add binary multiplication (`mulBits`) in $O(|a|(|a| + |b|))$ steps;
4. Bit-by-bit integer square root (`isqrtBits`) from MSB to LSB in $O(|x|^3)$ steps;
5. The full `fermatFactor` pipeline $s = \lfloor\sqrt{M}\rfloor$,
   $A = \lceil\sqrt{M}\rceil$, $b = \lfloor\sqrt{A^2 - M}\rfloor$, emitting
   $(\mathrm{encodeNat}(A - b), \mathrm{encodeNat}(A + b))$ in `encodingProd` format on a
   `Bool ⊕ Bool` output stack in $O((L + 1)^4)$ steps.

Source: B. de Weger, *Cryptanalysis of RSA with Small Prime Difference*, Applicable Algebra in
Engineering, Communication and Computing 13 (2002), 17–28, Sections 2 and 3.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.FermatFactoringWanted

open Polynomial Cslib.Crypto.PublicKey.Assumptions Cslib.Crypto.PublicKey.RSA
open Turing Computability Function MetaMathlibExt.TM2Program

/-! ### Part 1: Pure LSB-first binary arithmetic specifications -/

private def val : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

private lemma val_append (xs ys : List Bool) :
    val (xs ++ ys) = val xs + 2 ^ xs.length * val ys := by
  induction xs with
  | nil => simp [val]
  | cons b xs ih =>
    simp only [List.cons_append, val, List.length_cons, pow_succ, ih]
    ring

private lemma val_lt_two_pow (xs : List Bool) : val xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [val]
  | cons b xs ih =>
    simp only [val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma val_replicate_false (k : ℕ) : val (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val, ih]

private lemma val_bit_pow (k : ℕ) : val (List.replicate k false ++ [true]) = 2 ^ k := by
  rw [val_append, val_replicate_false, List.length_replicate]
  simp [val]

private lemma val_encodePosNum (p : PosNum) : val (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, val, Bool.toNat_false, zero_add, ih, PosNum.cast_bit0]
    ring
  | bit1 p ih =>
    simp only [encodePosNum, val, Bool.toNat_true, ih, PosNum.cast_bit1]
    ring

private lemma val_encodeNat (n : ℕ) : val (encodeNat n) = n := by
  unfold encodeNat encodeNum
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa using this
    simp [hn, val]
  | pos p =>
    have hn : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa using this
    rw [val_encodePosNum, hn]

private def stripLeadFalse : List Bool → List Bool
  | false :: xs => stripLeadFalse xs
  | xs => xs

private lemma stripLeadFalse_length_le (xs : List Bool) :
    (stripLeadFalse xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [stripLeadFalse]
  | cons b xs ih =>
    cases b
    · simp only [stripLeadFalse, List.length_cons]; omega
    · simp [stripLeadFalse]

private lemma val_stripLeadFalse_reverse (xs : List Bool) :
    val (stripLeadFalse xs).reverse = val xs.reverse := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | true => rfl
    | false =>
      simp only [stripLeadFalse, ih, List.reverse_cons, val_append, val, Bool.toNat_false]
      ring

private lemma stripLeadFalse_head_ne_false :
    ∀ xs : List Bool, stripLeadFalse xs = [] ∨ ∃ ys, stripLeadFalse xs = true :: ys
  | [] => Or.inl rfl
  | false :: xs => stripLeadFalse_head_ne_false xs
  | true :: xs => Or.inr ⟨xs, rfl⟩

private lemma eq_encodeNat_of_head_true :
    ∀ xs : List Bool, (xs = [] ∨ ∃ ys, xs = true :: ys) →
      xs.reverse = encodeNat (val xs.reverse) := by
  intro xs h
  rcases h with rfl | ⟨ys, rfl⟩
  · rfl
  · suffices ∀ (l : List Bool) (hl : l ≠ []), l.getLast hl = true →
        l = encodeNat (val l) by
      refine this (true :: ys).reverse (by simp) (by simp)
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons b tl ih =>
      intro hl hlast
      cases tl with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        subst hlast
        rfl
      | cons b' tl' =>
        have hlast' : (b' :: tl').getLast (List.cons_ne_nil _ _) = true := by
          simpa using hlast
        have htl : b' :: tl' = encodeNat (val (b' :: tl')) :=
          ih (List.cons_ne_nil _ _) hlast'
        have hpos : 0 < val (b' :: tl') := by
          by_contra h0
          have hv0 : val (b' :: tl') = 0 := by omega
          rw [hv0] at htl
          simp [encodeNat, encodeNum] at htl
        obtain ⟨p, hp⟩ : ∃ p : PosNum, ((val (b' :: tl') : ℕ) : Num) = Num.pos p := by
          cases hnum : ((val (b' :: tl') : ℕ) : Num) with
          | zero =>
            have : val (b' :: tl') = 0 := by
              have := congrArg (fun m : Num => (m : ℕ)) hnum
              simpa using this
            omega
          | pos p => exact ⟨p, rfl⟩
        have hp_nat : (p : ℕ) = val (b' :: tl') := by
          have := congrArg (fun m : Num => (m : ℕ)) hp
          simpa using this.symm
        have henc_tl : encodePosNum p = b' :: tl' := by
          rw [htl]
          simp [encodeNat, encodeNum, hp]
        cases b with
        | false =>
          have hcast : ((val (false :: b' :: tl') : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
            have hv : val (false :: b' :: tl') = (PosNum.bit0 p : ℕ) := by
              simp only [val, Bool.toNat_false, zero_add, PosNum.cast_bit0, hp_nat]
              ring
            rw [hv]
            exact Num.of_to_nat (Num.pos (PosNum.bit0 p))
          simp only [encodeNat, encodeNum, hcast, encodePosNum, henc_tl]
        | true =>
          have hcast : ((val (true :: b' :: tl') : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
            have hv : val (true :: b' :: tl') = (PosNum.bit1 p : ℕ) := by
              simp only [val, Bool.toNat_true, PosNum.cast_bit1, hp_nat]
              ring
            rw [hv]
            exact Num.of_to_nat (Num.pos (PosNum.bit1 p))
          simp only [encodeNat, encodeNum, hcast, encodePosNum, henc_tl]

private lemma stripLeadFalse_reverse_eq_encodeNat (xs : List Bool) :
    (stripLeadFalse xs.reverse).reverse = encodeNat (val xs) := by
  have h := eq_encodeNat_of_head_true (stripLeadFalse xs.reverse)
    (stripLeadFalse_head_ne_false xs.reverse)
  rw [val_stripLeadFalse_reverse, List.reverse_reverse] at h
  exact h

/-- Reversed (MSB-first) result of LSB-first binary addition with carry. -/
private def addBitsRev : Bool → List Bool → List Bool → List Bool → List Bool
  | false, [], [], acc => acc
  | true, [], [], acc => true :: acc
  | c, x :: xs, [], acc =>
    let s := x.toNat + 0 + c.toNat
    addBitsRev (decide (2 ≤ s)) xs [] (decide (s % 2 = 1) :: acc)
  | c, [], y :: ys, acc =>
    let s := 0 + y.toNat + c.toNat
    addBitsRev (decide (2 ≤ s)) [] ys (decide (s % 2 = 1) :: acc)
  | c, x :: xs, y :: ys, acc =>
    let s := x.toNat + y.toNat + c.toNat
    addBitsRev (decide (2 ≤ s)) xs ys (decide (s % 2 = 1) :: acc)

private lemma addBitsRev_spec (c : Bool) (a b acc : List Bool) :
    val (addBitsRev c a b acc).reverse =
      val acc.reverse + 2 ^ acc.length * (val a + val b + c.toNat) ∧
    (addBitsRev c a b acc).length ≤ acc.length + max a.length b.length + 1 := by
  induction a generalizing b c acc with
  | nil =>
    induction b generalizing c acc with
    | nil =>
      cases c with
      | false => simp [addBitsRev, val]
      | true =>
        refine ⟨?_, by simp [addBitsRev]⟩
        simp only [addBitsRev, List.reverse_cons, val_append, List.length_reverse, val,
          Bool.toNat_true]
    | cons y ys ihb =>
      simp only [addBitsRev]
      obtain ⟨hv, hl⟩ := ihb (decide (2 ≤ 0 + y.toNat + c.toNat))
        (decide ((0 + y.toNat + c.toNat) % 2 = 1) :: acc)
      refine ⟨?_, ?_⟩
      · rw [hv]
        simp only [List.reverse_cons, val_append, List.length_reverse, List.length_cons, val,
          pow_succ]
        cases y <;> cases c <;> simp <;> ring
      · simp only [List.length_cons, List.length_nil] at hl ⊢
        omega
  | cons x xs iha =>
    cases b with
    | nil =>
      simp only [addBitsRev]
      obtain ⟨hv, hl⟩ := iha (decide (2 ≤ x.toNat + 0 + c.toNat)) []
        (decide ((x.toNat + 0 + c.toNat) % 2 = 1) :: acc)
      refine ⟨?_, ?_⟩
      · rw [hv]
        simp only [List.reverse_cons, val_append, List.length_reverse, List.length_cons, val,
          pow_succ]
        cases x <;> cases c <;> simp <;> ring
      · simp only [List.length_cons, List.length_nil] at hl ⊢
        omega
    | cons y ys =>
      simp only [addBitsRev]
      obtain ⟨hv, hl⟩ := iha (decide (2 ≤ x.toNat + y.toNat + c.toNat)) ys
        (decide ((x.toNat + y.toNat + c.toNat) % 2 = 1) :: acc)
      refine ⟨?_, ?_⟩
      · rw [hv]
        simp only [List.reverse_cons, val_append, List.length_reverse, List.length_cons, val,
          pow_succ]
        cases x <;> cases y <;> cases c <;> simp <;> ring
      · simp only [List.length_cons] at hl ⊢
        omega

private def addBits (c : Bool) (a b : List Bool) : List Bool :=
  (addBitsRev c a b []).reverse

private lemma addBits_val (c : Bool) (a b : List Bool) :
    val (addBits c a b) = val a + val b + c.toNat := by
  have h := (addBitsRev_spec c a b []).1
  simpa [addBits, val] using h

private lemma addBits_length_le (c : Bool) (a b : List Bool) :
    (addBits c a b).length ≤ max a.length b.length + 1 := by
  have h := (addBitsRev_spec c a b []).2
  simpa [addBits] using h

/-- Reversed (MSB-first) result and final borrow of LSB-first binary subtraction `a - b - bw`. -/
private def subBitsRev : Bool → List Bool → List Bool → List Bool → Bool × List Bool
  | bw, [], [], acc => (bw, acc)
  | bw, x :: xs, [], acc =>
    let av := x.toNat
    let bv := 0 + bw.toNat
    let newBw := decide (av < bv)
    let bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
    subBitsRev newBw xs [] (bit :: acc)
  | bw, [], y :: ys, acc =>
    let av := 0
    let bv := y.toNat + bw.toNat
    let newBw := decide (av < bv)
    let bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
    subBitsRev newBw [] ys (bit :: acc)
  | bw, x :: xs, y :: ys, acc =>
    let av := x.toNat
    let bv := y.toNat + bw.toNat
    let newBw := decide (av < bv)
    let bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
    subBitsRev newBw xs ys (bit :: acc)

private lemma subBitsRev_spec (bw : Bool) (a b acc : List Bool) :
    let res := subBitsRev bw a b acc
    (res.1 = true ↔ val a < val b + bw.toNat) ∧
    (res.1 = false →
      val res.2.reverse = val acc.reverse + 2 ^ acc.length * (val a - val b - bw.toNat)) ∧
    res.2.length = acc.length + max a.length b.length := by
  induction a generalizing b bw acc with
  | nil =>
    induction b generalizing bw acc with
    | nil =>
      cases bw <;> simp [subBitsRev, val]
    | cons y ys ihb =>
      simp only [subBitsRev]
      set av := (0 : ℕ)
      set bv := y.toNat + bw.toNat
      set nbw := decide (av < bv)
      set bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
      obtain ⟨hbw, hval, hlen⟩ := ihb nbw (bit :: acc)
      refine ⟨?_, ?_, ?_⟩
      · rw [hbw]
        simp only [val, av, bv, nbw]
        cases y <;> cases bw <;> simp
      · intro hnbw
        rw [hval hnbw]
        simp only [List.reverse_cons, val_append, List.length_reverse, List.length_cons, val,
          pow_succ]
        have hge : ¬ (0 < val ys + nbw.toNat) := by
          intro hlt
          have := hbw.mpr hlt
          rw [hnbw] at this
          exact Bool.false_ne_true this
        simp only [av, bv, nbw, bit] at hge ⊢
        cases y <;> cases bw <;> simp at hge ⊢
      · simp only [hlen, List.length_cons, List.length_nil]
        omega
  | cons x xs iha =>
    cases b with
    | nil =>
      simp only [subBitsRev]
      set av := x.toNat
      set bv := (0 : ℕ) + bw.toNat
      set nbw := decide (av < bv)
      set bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
      obtain ⟨hbw, hval, hlen⟩ := iha nbw [] (bit :: acc)
      refine ⟨?_, ?_, ?_⟩
      · rw [hbw]
        simp only [val, av, bv, nbw]
        cases x <;> cases bw <;> simp
      · intro hnbw
        rw [hval hnbw]
        simp only [List.reverse_cons, val_append, List.length_reverse, List.length_cons, val,
          pow_succ]
        have hge : ¬ (val xs < 0 + nbw.toNat) := by
          intro hlt
          have := hbw.mpr hlt
          rw [hnbw] at this
          exact Bool.false_ne_true this
        simp only [av, bv, nbw, bit] at hge ⊢
        have hrearr : val acc.reverse + 2 ^ acc.length *
            ((decide ((if x.toNat < 0 + bw.toNat then x.toNat + 2 - (0 + bw.toNat)
              else x.toNat - (0 + bw.toNat)) = 1)).toNat + 2 * 0) +
            2 ^ acc.length * 2 * (val xs - 0 - (decide (x.toNat < 0 + bw.toNat)).toNat) =
            val acc.reverse + 2 ^ acc.length *
              ((decide ((if x.toNat < 0 + bw.toNat then x.toNat + 2 - (0 + bw.toNat)
                else x.toNat - (0 + bw.toNat)) = 1)).toNat +
                2 * (val xs - 0 - (decide (x.toNat < 0 + bw.toNat)).toNat)) := by ring
        rw [hrearr]
        congr 2
        cases x <;> cases bw <;> simp at hge ⊢
        omega
      · simp only [hlen, List.length_cons, List.length_nil]
        omega
    | cons y ys =>
      simp only [subBitsRev]
      set av := x.toNat
      set bv := y.toNat + bw.toNat
      set nbw := decide (av < bv)
      set bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
      obtain ⟨hbw, hval, hlen⟩ := iha nbw ys (bit :: acc)
      refine ⟨?_, ?_, ?_⟩
      · rw [hbw]
        simp only [val, av, bv, nbw]
        cases x <;> cases y <;> cases bw <;> simp <;> omega
      · intro hnbw
        rw [hval hnbw]
        simp only [List.reverse_cons, val_append, List.length_reverse, List.length_cons, val,
          pow_succ]
        have hge : ¬ (val xs < val ys + nbw.toNat) := by
          intro hlt
          have := hbw.mpr hlt
          rw [hnbw] at this
          exact Bool.false_ne_true this
        simp only [av, bv, nbw, bit] at hge ⊢
        have hrearr : val acc.reverse + 2 ^ acc.length *
            ((decide ((if x.toNat < y.toNat + bw.toNat then x.toNat + 2 - (y.toNat + bw.toNat)
              else x.toNat - (y.toNat + bw.toNat)) = 1)).toNat + 2 * 0) +
            2 ^ acc.length * 2 * (val xs - val ys - (decide (x.toNat < y.toNat + bw.toNat)).toNat) =
            val acc.reverse + 2 ^ acc.length *
              ((decide ((if x.toNat < y.toNat + bw.toNat then x.toNat + 2 - (y.toNat + bw.toNat)
                else x.toNat - (y.toNat + bw.toNat)) = 1)).toNat +
                2 * (val xs - val ys - (decide (x.toNat < y.toNat + bw.toNat)).toNat)) := by ring
        rw [hrearr]
        congr 2
        cases x <;> cases y <;> cases bw <;> simp at hge ⊢ <;> omega
      · simp only [hlen, List.length_cons]
        omega

private def subBits (a b : List Bool) : Bool × List Bool :=
  let res := subBitsRev false a b []
  (res.1, res.2.reverse)

private lemma subBits_borrow_iff (a b : List Bool) :
    (subBits a b).1 = true ↔ val a < val b := by
  have h := (subBitsRev_spec false a b []).1
  simpa [subBits] using h

private lemma subBits_val (a b : List Bool) (h : val b ≤ val a) :
    val (subBits a b).2 = val a - val b := by
  have hbw : (subBits a b).1 = false := by
    cases hb : (subBits a b).1 with
    | false => rfl
    | true =>
      have hlt := (subBits_borrow_iff a b).mp hb
      omega
  have hv := (subBitsRev_spec false a b []).2.1 hbw
  simpa [subBits, val] using hv

private lemma subBits_length (a b : List Bool) :
    (subBits a b).2.length = max a.length b.length := by
  have h := (subBitsRev_spec false a b []).2.2
  simpa [subBits] using h

/-- Shift-and-add LSB-first binary multiplication. -/
private def mulBitsLoop : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | false :: xs, b, acc => mulBitsLoop xs (false :: b) acc
  | true :: xs, b, acc => mulBitsLoop xs (false :: b) (addBits false acc b)

private lemma mulBitsLoop_val (a b acc : List Bool) :
    val (mulBitsLoop a b acc) = val acc + val a * val b := by
  induction a generalizing b acc with
  | nil => simp [mulBitsLoop, val]
  | cons bit xs ih =>
    cases bit with
    | false =>
      simp only [mulBitsLoop, ih, val, Bool.toNat_false, zero_add]
      ring
    | true =>
      simp only [mulBitsLoop, ih, addBits_val, val, Bool.toNat_true, Bool.toNat_false,
        zero_add, add_zero]
      ring

private lemma mulBitsLoop_length_le (a b acc : List Bool) :
    (mulBitsLoop a b acc).length ≤ max acc.length (b.length + a.length) + a.length := by
  induction a generalizing b acc with
  | nil => simp [mulBitsLoop]
  | cons bit xs ih =>
    cases bit with
    | false =>
      have h := ih (false :: b) acc
      simp only [mulBitsLoop, List.length_cons] at h ⊢
      omega
    | true =>
      have h := ih (false :: b) (addBits false acc b)
      have ha := addBits_length_le false acc b
      simp only [mulBitsLoop, List.length_cons] at h ⊢
      omega

private def mulBits (a b : List Bool) : List Bool :=
  mulBitsLoop a b []

private lemma mulBits_val (a b : List Bool) : val (mulBits a b) = val a * val b := by
  simpa [mulBits, val] using mulBitsLoop_val a b []

private lemma mulBits_length_le (a b : List Bool) :
    (mulBits a b).length ≤ 2 * a.length + b.length := by
  have h := mulBitsLoop_length_le a b []
  simp only [List.length_nil, Nat.zero_max] at h
  unfold mulBits
  omega

private lemma eq_sqrt_of_sq_le_lt {r n : ℕ} (hlo : r ^ 2 ≤ n) (hhi : n < (r + 1) ^ 2) :
    r = Nat.sqrt n := by
  have h1 : r ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hlo)
  have h2 : Nat.sqrt n < r + 1 := Nat.sqrt_lt.mpr (by simpa [sq] using hhi)
  omega

/-- Bit-by-bit integer square root loop, testing `bit = 2^k` down to `2^0`. -/
private def isqrtLoop (x : List Bool) : List Bool → List Bool → List Bool
  | r, [] => r
  | r, _ :: bitTail =>
    let cand := addBits false r (if bitTail.isEmpty then [true] else false :: bitTail)
    let sq := mulBits cand cand
    let r' := if (subBits x sq).1 then r else cand
    isqrtLoop x r' bitTail

private lemma isqrtLoop_inv (x r : List Bool) (k : ℕ)
    (hlo : val r ^ 2 ≤ val x) (hhi : val x < (val r + 2 ^ (k + 1)) ^ 2) :
    val (isqrtLoop x r (List.replicate k false ++ [true])) = Nat.sqrt (val x) ∧
    (isqrtLoop x r (List.replicate k false ++ [true])).length ≤
      max r.length (k + 1) + (k + 1) := by
  induction k generalizing r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, isqrtLoop, List.isEmpty_nil, ↓reduceIte]
    set cand := addBits false r [true]
    have hcand : val cand = val r + 1 := by
      simp [cand, addBits_val, val]
    have hcand_len : cand.length ≤ max r.length 1 + 1 := by
      simpa [cand] using addBits_length_le false r [true]
    have hsq : val (mulBits cand cand) = (val r + 1) ^ 2 := by
      rw [mulBits_val, hcand, sq]
    cases hbw : (subBits x (mulBits cand cand)).1 with
    | false =>
      have hle : (val r + 1) ^ 2 ≤ val x := by
        rw [← hsq]
        by_contra hlt
        push Not at hlt
        have := (subBits_borrow_iff x (mulBits cand cand)).mpr hlt
        rw [hbw] at this
        exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, hcand_len⟩
      rw [hcand]
      exact eq_sqrt_of_sq_le_lt hle (by simpa [pow_one] using hhi)
    | true =>
      have hlt : val x < (val r + 1) ^ 2 := by
        rw [← hsq]
        exact (subBits_borrow_iff x (mulBits cand cand)).mp hbw
      simp only [↓reduceIte]
      refine ⟨eq_sqrt_of_sq_le_lt hlo hlt, by omega⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, isqrtLoop]
    have hne : (List.replicate k false ++ [true]).isEmpty = false := by
      cases k <;> simp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set bit := false :: (List.replicate k false ++ [true])
    have hbit_eq : bit = List.replicate (k + 1) false ++ [true] := rfl
    have hbit_val : val bit = 2 ^ (k + 1) := by
      rw [hbit_eq, val_bit_pow]
    have hbit_len : bit.length = k + 2 := by
      simp [bit]
    set cand := addBits false r bit
    have hcand : val cand = val r + 2 ^ (k + 1) := by
      simp [cand, addBits_val, hbit_val]
    have hcand_len : cand.length ≤ max r.length (k + 2) + 1 := by
      have := addBits_length_le false r bit
      rw [hbit_len] at this
      exact this
    have hsq : val (mulBits cand cand) = (val r + 2 ^ (k + 1)) ^ 2 := by
      rw [mulBits_val, hcand, sq]
    cases hbw : (subBits x (mulBits cand cand)).1 with
    | false =>
      have hle : (val r + 2 ^ (k + 1)) ^ 2 ≤ val x := by
        rw [← hsq]
        by_contra hlt
        push Not at hlt
        have := (subBits_borrow_iff x (mulBits cand cand)).mpr hlt
        rw [hbw] at this
        exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhi' : val x < (val cand + 2 ^ (k + 1)) ^ 2 := by
        rw [hcand]
        have heq : val r + 2 ^ (k + 1) + 2 ^ (k + 1) = val r + 2 ^ (k + 1 + 1) := by
          rw [pow_succ]; ring
        rw [heq]
        exact hhi
      obtain ⟨hv, hl⟩ := ih cand (hcand ▸ hle) hhi'
      exact ⟨hv, by omega⟩
    | true =>
      have hlt : val x < (val r + 2 ^ (k + 1)) ^ 2 := by
        rw [← hsq]
        exact (subBits_borrow_iff x (mulBits cand cand)).mp hbw
      simp only [↓reduceIte]
      obtain ⟨hv, hl⟩ := ih r hlo hlt
      exact ⟨hv, by omega⟩

private def isqrtBits (x : List Bool) : List Bool :=
  match x with
  | [] => []
  | _ :: tl => isqrtLoop x [] (List.replicate tl.length false ++ [true])

private lemma isqrtBits_spec (x : List Bool) :
    val (isqrtBits x) = Nat.sqrt (val x) ∧ (isqrtBits x).length ≤ 2 * x.length := by
  cases x with
  | nil => simp [isqrtBits, val]
  | cons b tl =>
    simp only [isqrtBits]
    have hhi : val (b :: tl) < (val [] + 2 ^ (tl.length + 1)) ^ 2 := by
      have h1 : val (b :: tl) < 2 ^ (b :: tl).length := val_lt_two_pow (b :: tl)
      have h2 : (2 : ℕ) ^ (tl.length + 1) ≤ (2 ^ (tl.length + 1)) ^ 2 :=
        Nat.le_self_pow (by decide) _
      simp only [List.length_cons, val, zero_add] at h1 ⊢
      omega
    obtain ⟨hv, hl⟩ := isqrtLoop_inv (b :: tl) [] tl.length (by simp [val]) hhi
    refine ⟨hv, ?_⟩
    simp only [List.length_nil, Nat.zero_max, List.length_cons] at hl ⊢
    omega

/-! ### Part 2: Finite-alphabet multi-stack TM2 for `fermatFactor` -/

private inductive FK
  | inp | out | sM | sA | sX | sR | sBit | sCand
  | sMulA | sMulB | sMulRes | sAddA | sAddB | sAddRes | sSubA | sSubB | sSubRes
  | sTmp | sTmp2
  deriving DecidableEq

private instance : Fintype FK :=
  ⟨⟨([.inp, .out, .sM, .sA, .sX, .sR, .sBit, .sCand, .sMulA, .sMulB, .sMulRes,
      .sAddA, .sAddB, .sAddRes, .sSubA, .sSubB, .sSubRes, .sTmp, .sTmp2] : List FK), by decide⟩,
    fun x => by cases x <;> decide⟩

@[reducible]
private def FΓ : FK → Type
  | .out => Bool ⊕ Bool
  | _ => Bool

private instance : ∀ k, Fintype (FΓ k) := fun k => by
  cases k <;> dsimp [FΓ] <;> infer_instance

private inductive FLab
  | main
  | initCopy1 | initCopy2 | initCopy3
  | phase1Copy1 | phase1Copy2 | phase1Copy3
  | phase1Copy4 | phase1Copy5 | phase1Copy6
  | phase1CallMul
  | phase1MoveS2_1 | phase1MoveS2_2
  | phase1CopyM1 | phase1CopyM2 | phase1CopyM3
  | phase1CallSub
  | phase1ClearSubRes | phase1BranchEq
  | phase1MoveA1 | phase1MoveA2 | phase1CallInc
  | phase1StoreA1 | phase1StoreA2
  | phase2Prep | phase2CopyA1 | phase2CopyA2 | phase2CopyA3
  | phase2CallMul
  | phase2MoveA2_1 | phase2MoveA2_2
  | phase2MoveM1 | phase2MoveM2 | phase2CallSub
  | phase2MoveD1 | phase2MoveD2 | phase2CallSqrt
  | phase3CopyA1 | phase3CopyA2 | phase3CopyA3
  | phase3CopyB1 | phase3CopyB2 | phase3CopyB3 | phase3CallAdd
  | phase3RevHi | phase3StripHi | phase3EmitHi
  | phase3MoveA1 | phase3MoveA2
  | phase3MoveB1 | phase3MoveB2 | phase3CallSub
  | phase3RevLo | phase3StripLo | phase3EmitLo
  | finish
  -- Subroutines: add, sub, mul, sqrt
  | addLoop | addRev | addDone
  | subLoop | subRev | subDone
  | mulLoop | mulCleanB | mulDone
  | mulCopyB1 | mulCopyB2 | mulCopyB3
  | mulMoveAcc1 | mulMoveAcc2 | mulCallAdd
  | mulAfterAdd | mulAfterAdd2 | mulShiftB
  | sqrtInit | sqrtCopyX1 | sqrtCopyX2 | sqrtPopOne | sqrtBuildBit
  | sqrtLoop | sqrtCleanX | sqrtDone
  | sqrtCopyR1 | sqrtCopyR2 | sqrtCopyR3
  | sqrtCopyBit1 | sqrtCopyBit2 | sqrtCopyBit3 | sqrtCallAdd
  | sqrtAfterAdd1 | sqrtAfterAdd2 | sqrtAfterAdd3 | sqrtCallMul
  | sqrtAfterMulCopyX1 | sqrtAfterMulCopyX2 | sqrtAfterMulCopyX3
  | sqrtAfterMulMoveSq1 | sqrtAfterMulMoveSq2 | sqrtCallSub
  | sqrtAfterSubClear | sqrtAfterSubBranch
  | sqrtClearR | sqrtMoveCand1 | sqrtMoveCand2
  | sqrtClearCand | sqrtPopBit
  deriving DecidableEq

private instance : Fintype FLab :=
  ⟨⟨([.main, .initCopy1, .initCopy2, .initCopy3,
      .phase1Copy1, .phase1Copy2, .phase1Copy3, .phase1Copy4, .phase1Copy5, .phase1Copy6,
      .phase1CallMul, .phase1MoveS2_1, .phase1MoveS2_2,
      .phase1CopyM1, .phase1CopyM2, .phase1CopyM3, .phase1CallSub,
      .phase1ClearSubRes, .phase1BranchEq, .phase1MoveA1, .phase1MoveA2, .phase1CallInc,
      .phase1StoreA1, .phase1StoreA2,
      .phase2Prep, .phase2CopyA1, .phase2CopyA2, .phase2CopyA3, .phase2CallMul,
      .phase2MoveA2_1, .phase2MoveA2_2, .phase2MoveM1, .phase2MoveM2, .phase2CallSub,
      .phase2MoveD1, .phase2MoveD2, .phase2CallSqrt,
      .phase3CopyA1, .phase3CopyA2, .phase3CopyA3,
      .phase3CopyB1, .phase3CopyB2, .phase3CopyB3, .phase3CallAdd,
      .phase3RevHi, .phase3StripHi, .phase3EmitHi,
      .phase3MoveA1, .phase3MoveA2, .phase3MoveB1, .phase3MoveB2, .phase3CallSub,
      .phase3RevLo, .phase3StripLo, .phase3EmitLo, .finish,
      .addLoop, .addRev, .addDone, .subLoop, .subRev, .subDone,
      .mulLoop, .mulCleanB, .mulDone, .mulCopyB1, .mulCopyB2, .mulCopyB3,
      .mulMoveAcc1, .mulMoveAcc2, .mulCallAdd, .mulAfterAdd, .mulAfterAdd2, .mulShiftB,
      .sqrtInit, .sqrtCopyX1, .sqrtCopyX2, .sqrtPopOne, .sqrtBuildBit,
      .sqrtLoop, .sqrtCleanX, .sqrtDone,
      .sqrtCopyR1, .sqrtCopyR2, .sqrtCopyR3, .sqrtCopyBit1, .sqrtCopyBit2, .sqrtCopyBit3,
      .sqrtCallAdd, .sqrtAfterAdd1, .sqrtAfterAdd2, .sqrtAfterAdd3, .sqrtCallMul,
      .sqrtAfterMulCopyX1, .sqrtAfterMulCopyX2, .sqrtAfterMulCopyX3,
      .sqrtAfterMulMoveSq1, .sqrtAfterMulMoveSq2, .sqrtCallSub,
      .sqrtAfterSubClear, .sqrtAfterSubBranch,
      .sqrtClearR, .sqrtMoveCand1, .sqrtMoveCand2, .sqrtClearCand, .sqrtPopBit] : List FLab),
    by decide⟩, fun x => by cases x <;> decide⟩

private structure FState where
  flag : Bool
  b1 : Option Bool
  b2 : Option Bool
  rAdd : Fin 4
  rSub : Fin 4
  rMul : Fin 3
  rSqrt : Bool
  deriving DecidableEq

private instance : Fintype FState :=
  Fintype.ofEquiv (Bool × Option Bool × Option Bool × Fin 4 × Fin 4 × Fin 3 × Bool)
    { toFun := fun ⟨f, b1, b2, ra, rs, rm, rq⟩ => ⟨f, b1, b2, ra, rs, rm, rq⟩
      invFun := fun ⟨f, b1, b2, ra, rs, rm, rq⟩ => ⟨f, b1, b2, ra, rs, rm, rq⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

private def initFState : FState := ⟨false, none, none, 0, 0, 0, false⟩

private def retAddLab : Fin 4 → FLab
  | ⟨0, _⟩ => .mulAfterAdd
  | ⟨1, _⟩ => .sqrtAfterAdd1
  | ⟨2, _⟩ => .phase1StoreA1
  | ⟨3, _⟩ => .phase3RevHi

private def retSubLab : Fin 4 → FLab
  | ⟨0, _⟩ => .sqrtAfterSubClear
  | ⟨1, _⟩ => .phase1ClearSubRes
  | ⟨2, _⟩ => .phase2MoveD1
  | ⟨3, _⟩ => .phase3RevLo

private def retMulLab : Fin 3 → FLab
  | ⟨0, _⟩ => .sqrtAfterMulCopyX1
  | ⟨1, _⟩ => .phase1MoveS2_1
  | ⟨2, _⟩ => .phase2MoveA2_1

private def retSqrtLab : Bool → FLab
  | false => .phase1Copy1
  | true => .phase3CopyA1

/-- Helper statements on `Bool`-alphabet stacks. -/
private def clearB (k : FK) (hk : FΓ k = Bool) (self next : FLab) :
    TM2.Stmt FΓ FLab FState :=
  .pop k (fun s o => { s with b1 := o.map (hk ▸ ·) })
    (.branch (fun s => s.b1.isSome) (.goto fun _ => self) (.goto fun _ => next))

private def revB (src dst : FK) (hsrc : FΓ src = Bool) (hdst : FΓ dst = Bool)
    (self next : FLab) : TM2.Stmt FΓ FLab FState :=
  .pop src (fun s o => { s with b1 := o.map (hsrc ▸ ·) })
    (.branch (fun s => s.b1.isSome)
      (.push dst (fun s => hdst.symm ▸ (s.b1.getD false)) (.goto fun _ => self))
      (.goto fun _ => next))

private def copy2B (src d1 d2 : FK) (hsrc : FΓ src = Bool) (hd1 : FΓ d1 = Bool)
    (hd2 : FΓ d2 = Bool) (self next : FLab) : TM2.Stmt FΓ FLab FState :=
  .pop src (fun s o => { s with b1 := o.map (hsrc ▸ ·) })
    (.branch (fun s => s.b1.isSome)
      (.push d1 (fun s => hd1.symm ▸ (s.b1.getD false))
        (.push d2 (fun s => hd2.symm ▸ (s.b1.getD false)) (.goto fun _ => self)))
      (.goto fun _ => next))

private def stripB (k : FK) (hk : FΓ k = Bool) (self next : FLab) :
    TM2.Stmt FΓ FLab FState :=
  .peek k (fun s o => { s with b1 := o.map (hk ▸ ·) })
    (.branch (fun s => s.b1 == some false)
      (.pop k (fun s _ => s) (.goto fun _ => self))
      (.goto fun _ => next))

private def emitOut (src : FK) (hsrc : FΓ src = Bool) (tag : Bool → Bool ⊕ Bool)
    (self next : FLab) : TM2.Stmt FΓ FLab FState :=
  .pop src (fun s o => { s with b1 := o.map (hsrc ▸ ·) })
    (.branch (fun s => s.b1.isSome)
      (.push .out (fun s => tag (s.b1.getD false)) (.goto fun _ => self))
      (.goto fun _ => next))

private def fProg : FLab → TM2.Stmt FΓ FLab FState
  -- Phase 0: copy inp -> sM and sX, call sqrt(M)
  | .main => .goto fun _ => .initCopy1
  | .initCopy1 => copy2B .inp .sTmp .sTmp2 rfl rfl rfl .initCopy1 .initCopy2
  | .initCopy2 => revB .sTmp .sM rfl rfl .initCopy2 .initCopy3
  | .initCopy3 =>
    revB .sTmp2 .sX rfl rfl .initCopy3 .sqrtInit
  -- Phase 1: sR holds s = sqrt(M). Copy sR -> sA, sMulA, sMulB; compute s^2; check s^2 < M.
  | .phase1Copy1 => copy2B .sR .sTmp .sTmp2 rfl rfl rfl .phase1Copy1 .phase1Copy2
  | .phase1Copy2 => revB .sTmp .sA rfl rfl .phase1Copy2 .phase1Copy3
  | .phase1Copy3 => copy2B .sTmp2 .sMulA .sMulB rfl rfl rfl .phase1Copy3 .phase1CallMul
  | .phase1Copy4 => .goto fun _ => .phase1CallMul
  | .phase1Copy5 => .goto fun _ => .phase1CallMul
  | .phase1Copy6 => .goto fun _ => .phase1CallMul
  | .phase1CallMul => .load (fun s => { s with rMul := 1 }) (.goto fun _ => .mulLoop)
  | .phase1MoveS2_1 => revB .sMulRes .sTmp rfl rfl .phase1MoveS2_1 .phase1MoveS2_2
  | .phase1MoveS2_2 => revB .sTmp .sSubA rfl rfl .phase1MoveS2_2 .phase1CopyM1
  | .phase1CopyM1 => copy2B .sM .sTmp .sTmp2 rfl rfl rfl .phase1CopyM1 .phase1CopyM2
  | .phase1CopyM2 => revB .sTmp .sM rfl rfl .phase1CopyM2 .phase1CopyM3
  | .phase1CopyM3 => revB .sTmp2 .sSubB rfl rfl .phase1CopyM3 .phase1CallSub
  | .phase1CallSub =>
    .load (fun s => { s with flag := false, rSub := 1 }) (.goto fun _ => .subLoop)
  | .phase1ClearSubRes => clearB .sSubRes rfl .phase1ClearSubRes .phase1BranchEq
  | .phase1BranchEq =>
    .branch (fun s => s.flag) (.goto fun _ => .phase1MoveA1) (.goto fun _ => .phase2Prep)
  | .phase1MoveA1 => revB .sA .sTmp rfl rfl .phase1MoveA1 .phase1MoveA2
  | .phase1MoveA2 => revB .sTmp .sAddA rfl rfl .phase1MoveA2 .phase1CallInc
  | .phase1CallInc =>
    .load (fun s => { s with flag := true, rAdd := 2 }) (.goto fun _ => .addLoop)
  | .phase1StoreA1 => revB .sAddRes .sTmp rfl rfl .phase1StoreA1 .phase1StoreA2
  | .phase1StoreA2 => revB .sTmp .sA rfl rfl .phase1StoreA2 .phase2Prep
  -- Phase 2: sA holds A = ceil(sqrt M). Compute A^2, D = A^2 - M, b = sqrt(D).
  | .phase2Prep => copy2B .sA .sTmp .sTmp2 rfl rfl rfl .phase2Prep .phase2CopyA1
  | .phase2CopyA1 => revB .sTmp .sA rfl rfl .phase2CopyA1 .phase2CopyA2
  | .phase2CopyA2 => copy2B .sTmp2 .sMulA .sMulB rfl rfl rfl .phase2CopyA2 .phase2CallMul
  | .phase2CopyA3 => .goto fun _ => .phase2CallMul
  | .phase2CallMul => .load (fun s => { s with rMul := 2 }) (.goto fun _ => .mulLoop)
  | .phase2MoveA2_1 => revB .sMulRes .sTmp rfl rfl .phase2MoveA2_1 .phase2MoveA2_2
  | .phase2MoveA2_2 => revB .sTmp .sSubA rfl rfl .phase2MoveA2_2 .phase2MoveM1
  | .phase2MoveM1 => revB .sM .sTmp rfl rfl .phase2MoveM1 .phase2MoveM2
  | .phase2MoveM2 => revB .sTmp .sSubB rfl rfl .phase2MoveM2 .phase2CallSub
  | .phase2CallSub =>
    .load (fun s => { s with flag := false, rSub := 2 }) (.goto fun _ => .subLoop)
  | .phase2MoveD1 => revB .sSubRes .sTmp rfl rfl .phase2MoveD1 .phase2MoveD2
  | .phase2MoveD2 => revB .sTmp .sX rfl rfl .phase2MoveD2 .phase2CallSqrt
  | .phase2CallSqrt => .load (fun s => { s with rSqrt := true }) (.goto fun _ => .sqrtInit)
  -- Phase 3: sA = A, sR = b. Emit hi = A + b (.inr) then lo = A - b (.inl), then halt.
  | .phase3CopyA1 => copy2B .sA .sTmp .sTmp2 rfl rfl rfl .phase3CopyA1 .phase3CopyA2
  | .phase3CopyA2 => revB .sTmp .sA rfl rfl .phase3CopyA2 .phase3CopyA3
  | .phase3CopyA3 => revB .sTmp2 .sAddA rfl rfl .phase3CopyA3 .phase3CopyB1
  | .phase3CopyB1 => copy2B .sR .sTmp .sTmp2 rfl rfl rfl .phase3CopyB1 .phase3CopyB2
  | .phase3CopyB2 => revB .sTmp .sR rfl rfl .phase3CopyB2 .phase3CopyB3
  | .phase3CopyB3 => revB .sTmp2 .sAddB rfl rfl .phase3CopyB3 .phase3CallAdd
  | .phase3CallAdd =>
    .load (fun s => { s with flag := false, rAdd := 3 }) (.goto fun _ => .addLoop)
  | .phase3RevHi => revB .sAddRes .sTmp rfl rfl .phase3RevHi .phase3StripHi
  | .phase3StripHi => stripB .sTmp rfl .phase3StripHi .phase3EmitHi
  | .phase3EmitHi => emitOut .sTmp rfl Sum.inr .phase3EmitHi .phase3MoveA1
  | .phase3MoveA1 => revB .sA .sTmp rfl rfl .phase3MoveA1 .phase3MoveA2
  | .phase3MoveA2 => revB .sTmp .sSubA rfl rfl .phase3MoveA2 .phase3MoveB1
  | .phase3MoveB1 => revB .sR .sTmp rfl rfl .phase3MoveB1 .phase3MoveB2
  | .phase3MoveB2 => revB .sTmp .sSubB rfl rfl .phase3MoveB2 .phase3CallSub
  | .phase3CallSub =>
    .load (fun s => { s with flag := false, rSub := 3 }) (.goto fun _ => .subLoop)
  | .phase3RevLo => revB .sSubRes .sTmp rfl rfl .phase3RevLo .phase3StripLo
  | .phase3StripLo => stripB .sTmp rfl .phase3StripLo .phase3EmitLo
  | .phase3EmitLo => emitOut .sTmp rfl Sum.inl .phase3EmitLo .finish
  | .finish => .load (fun _ => initFState) .halt
  -- Subroutine: add
  | .addLoop =>
    .pop .sAddA (fun s o => { s with b1 := o })
      (.pop .sAddB (fun s o => { s with b2 := o })
        (.branch (fun s => s.b1.isNone && s.b2.isNone && !s.flag)
          (.goto fun _ => .addRev)
          (.push .sTmp
            (fun s => decide (((s.b1.getD false).toNat + (s.b2.getD false).toNat +
              s.flag.toNat) % 2 = 1))
            (.load (fun s => { s with
              flag := decide (2 ≤ (s.b1.getD false).toNat + (s.b2.getD false).toNat +
                s.flag.toNat) })
              (.goto fun _ => .addLoop)))))
  | .addRev => revB .sTmp .sAddRes rfl rfl .addRev .addDone
  | .addDone => .goto fun s => retAddLab s.rAdd
  -- Subroutine: sub
  | .subLoop =>
    .pop .sSubA (fun s o => { s with b1 := o })
      (.pop .sSubB (fun s o => { s with b2 := o })
        (.branch (fun s => s.b1.isNone && s.b2.isNone)
          (.goto fun _ => .subRev)
          (.push .sTmp
            (fun s =>
              let av := (s.b1.getD false).toNat
              let bv := (s.b2.getD false).toNat + s.flag.toNat
              decide ((if av < bv then av + 2 - bv else av - bv) = 1))
            (.load (fun s =>
              let av := (s.b1.getD false).toNat
              let bv := (s.b2.getD false).toNat + s.flag.toNat
              { s with flag := decide (av < bv) })
              (.goto fun _ => .subLoop)))))
  | .subRev => revB .sTmp .sSubRes rfl rfl .subRev .subDone
  | .subDone => .goto fun s => retSubLab s.rSub
  -- Subroutine: mul
  | .mulLoop =>
    .pop .sMulA (fun s o => { s with b1 := o })
      (.branch (fun s => s.b1.isNone)
        (.goto fun _ => .mulCleanB)
        (.branch (fun s => s.b1.getD false)
          (.goto fun _ => .mulCopyB1)
          (.goto fun _ => .mulShiftB)))
  | .mulCleanB => clearB .sMulB rfl .mulCleanB .mulDone
  | .mulDone => .goto fun s => retMulLab s.rMul
  | .mulCopyB1 => copy2B .sMulB .sTmp .sTmp2 rfl rfl rfl .mulCopyB1 .mulCopyB2
  | .mulCopyB2 => revB .sTmp .sMulB rfl rfl .mulCopyB2 .mulCopyB3
  | .mulCopyB3 => revB .sTmp2 .sAddB rfl rfl .mulCopyB3 .mulMoveAcc1
  | .mulMoveAcc1 => revB .sMulRes .sTmp rfl rfl .mulMoveAcc1 .mulMoveAcc2
  | .mulMoveAcc2 => revB .sTmp .sAddA rfl rfl .mulMoveAcc2 .mulCallAdd
  | .mulCallAdd =>
    .load (fun s => { s with flag := false, rAdd := 0 }) (.goto fun _ => .addLoop)
  | .mulAfterAdd => revB .sAddRes .sTmp rfl rfl .mulAfterAdd .mulAfterAdd2
  | .mulAfterAdd2 => revB .sTmp .sMulRes rfl rfl .mulAfterAdd2 .mulShiftB
  | .mulShiftB => .push .sMulB (fun _ => false) (.goto fun _ => .mulLoop)
  -- Subroutine: sqrt
  | .sqrtInit =>
    .peek .sX (fun s o => { s with b1 := o })
      (.branch (fun s => s.b1.isNone)
        (.goto fun _ => .sqrtDone)
        (.goto fun _ => .sqrtCopyX1))
  | .sqrtCopyX1 => copy2B .sX .sTmp .sTmp2 rfl rfl rfl .sqrtCopyX1 .sqrtCopyX2
  | .sqrtCopyX2 => revB .sTmp .sX rfl rfl .sqrtCopyX2 .sqrtPopOne
  | .sqrtPopOne =>
    .pop .sTmp2 (fun s _ => s) (.push .sBit (fun _ => true) (.goto fun _ => .sqrtBuildBit))
  | .sqrtBuildBit =>
    .pop .sTmp2 (fun s o => { s with b1 := o })
      (.branch (fun s => s.b1.isSome)
        (.push .sBit (fun _ => false) (.goto fun _ => .sqrtBuildBit))
        (.goto fun _ => .sqrtLoop))
  | .sqrtLoop =>
    .peek .sBit (fun s o => { s with b1 := o })
      (.branch (fun s => s.b1.isNone)
        (.goto fun _ => .sqrtCleanX)
        (.goto fun _ => .sqrtCopyR1))
  | .sqrtCleanX => clearB .sX rfl .sqrtCleanX .sqrtDone
  | .sqrtDone => .goto fun s => retSqrtLab s.rSqrt
  | .sqrtCopyR1 => copy2B .sR .sTmp .sTmp2 rfl rfl rfl .sqrtCopyR1 .sqrtCopyR2
  | .sqrtCopyR2 => revB .sTmp .sR rfl rfl .sqrtCopyR2 .sqrtCopyR3
  | .sqrtCopyR3 => revB .sTmp2 .sAddA rfl rfl .sqrtCopyR3 .sqrtCopyBit1
  | .sqrtCopyBit1 => copy2B .sBit .sTmp .sTmp2 rfl rfl rfl .sqrtCopyBit1 .sqrtCopyBit2
  | .sqrtCopyBit2 => revB .sTmp .sBit rfl rfl .sqrtCopyBit2 .sqrtCopyBit3
  | .sqrtCopyBit3 => revB .sTmp2 .sAddB rfl rfl .sqrtCopyBit3 .sqrtCallAdd
  | .sqrtCallAdd =>
    .load (fun s => { s with flag := false, rAdd := 1 }) (.goto fun _ => .addLoop)
  | .sqrtAfterAdd1 => copy2B .sAddRes .sTmp .sTmp2 rfl rfl rfl .sqrtAfterAdd1 .sqrtAfterAdd2
  | .sqrtAfterAdd2 => revB .sTmp .sCand rfl rfl .sqrtAfterAdd2 .sqrtAfterAdd3
  | .sqrtAfterAdd3 => copy2B .sTmp2 .sMulA .sMulB rfl rfl rfl .sqrtAfterAdd3 .sqrtCallMul
  | .sqrtCallMul => .load (fun s => { s with rMul := 0 }) (.goto fun _ => .mulLoop)
  | .sqrtAfterMulCopyX1 =>
    copy2B .sX .sTmp .sTmp2 rfl rfl rfl .sqrtAfterMulCopyX1 .sqrtAfterMulCopyX2
  | .sqrtAfterMulCopyX2 => revB .sTmp .sX rfl rfl .sqrtAfterMulCopyX2 .sqrtAfterMulCopyX3
  | .sqrtAfterMulCopyX3 => revB .sTmp2 .sSubA rfl rfl .sqrtAfterMulCopyX3 .sqrtAfterMulMoveSq1
  | .sqrtAfterMulMoveSq1 =>
    revB .sMulRes .sTmp rfl rfl .sqrtAfterMulMoveSq1 .sqrtAfterMulMoveSq2
  | .sqrtAfterMulMoveSq2 => revB .sTmp .sSubB rfl rfl .sqrtAfterMulMoveSq2 .sqrtCallSub
  | .sqrtCallSub =>
    .load (fun s => { s with flag := false, rSub := 0 }) (.goto fun _ => .subLoop)
  | .sqrtAfterSubClear => clearB .sSubRes rfl .sqrtAfterSubClear .sqrtAfterSubBranch
  | .sqrtAfterSubBranch =>
    .branch (fun s => s.flag) (.goto fun _ => .sqrtClearCand) (.goto fun _ => .sqrtClearR)
  | .sqrtClearR => clearB .sR rfl .sqrtClearR .sqrtMoveCand1
  | .sqrtMoveCand1 => revB .sCand .sTmp rfl rfl .sqrtMoveCand1 .sqrtMoveCand2
  | .sqrtMoveCand2 => revB .sTmp .sR rfl rfl .sqrtMoveCand2 .sqrtPopBit
  | .sqrtClearCand => clearB .sCand rfl .sqrtClearCand .sqrtPopBit
  | .sqrtPopBit => .pop .sBit (fun s _ => s) (.goto fun _ => .sqrtLoop)

/-! ### Part 3: Generic primitive `Run` lemmas -/

private lemma clearB_run {k : FK} {hk : FΓ k = Bool} {self next : FLab}
    (hp : fProg self = clearB k hk self next)
    (v : FState) (S : ∀ j, List (FΓ j)) :
    Run fProg ((S k).length + 1) ⟨some self, v, S⟩
      ⟨some next, { v with b1 := none }, update S k []⟩ := by
  generalize hxs : S k = xs
  induction xs generalizing v S with
  | nil =>
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some next, { v with b1 := none }, update S k []⟩ := by
      rw [hp]
      simp [clearB, hxs]
    exact Run.single hstep
  | cons x xs ih =>
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some self, { v with b1 := some (hk ▸ x) }, update S k xs⟩ := by
      rw [hp]
      simp [clearB, hxs]
    have h1 : Run fProg 1 ⟨some self, v, S⟩
        ⟨some self, { v with b1 := some (hk ▸ x) }, update S k xs⟩ :=
      Run.single hstep
    have h2 := ih { v with b1 := some (hk ▸ x) } (update S k xs) (by simp)
    simp only [update_idem] at h2
    exact (h1.trans h2).of_eq (by simp [Nat.add_comm])

private lemma revB_run {src dst : FK} {hsrc : FΓ src = Bool} {hdst : FΓ dst = Bool}
    {self next : FLab} (hne : src ≠ dst)
    (hp : fProg self = revB src dst hsrc hdst self next)
    (v : FState) (S : ∀ j, List (FΓ j)) :
    Run fProg ((S src).length + 1) ⟨some self, v, S⟩
      ⟨some next, { v with b1 := none },
        update (update S src []) dst ((S src).reverse.map (fun x => hdst.symm ▸ (hsrc ▸ x)) ++
          S dst)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some next, { v with b1 := none }, update (update S src []) dst (S dst)⟩ := by
      rw [hp]
      have hup1 : update S src [] = S := by rw [← hxs, update_eq_self]
      rw [hup1, update_eq_self]
      simp [revB, hxs]
    simpa [hxs] using Run.single hstep
  | cons x xs ih =>
    let S1 := update (update S src xs) dst ((hdst.symm ▸ (hsrc ▸ x)) :: S dst)
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some self, { v with b1 := some (hsrc ▸ x) }, S1⟩ := by
      rw [hp]
      simp [revB, hxs, S1, hne.symm]
    have h1 : Run fProg 1 ⟨some self, v, S⟩
        ⟨some self, { v with b1 := some (hsrc ▸ x) }, S1⟩ := Run.single hstep
    have hS1src : S1 src = xs := by simp [S1, hne]
    have h2 := ih { v with b1 := some (hsrc ▸ x) } S1 hS1src
    have hS1up : update (update S1 src []) dst
        (xs.reverse.map (fun y => hdst.symm ▸ (hsrc ▸ y)) ++ S1 dst) =
        update (update S src []) dst
          ((x :: xs).reverse.map (fun y => hdst.symm ▸ (hsrc ▸ y)) ++ S dst) := by
      funext j
      by_cases hjd : j = dst
      · subst hjd
        simp [S1]
      · by_cases hjs : j = src
        · subst hjs
          simp [S1, hne]
        · simp [S1, hjd, hjs]
    rw [hS1up] at h2
    exact (h1.trans h2).of_eq (by simp [Nat.add_comm])

private lemma copy2B_run {src d1 d2 : FK} {hsrc : FΓ src = Bool} {hd1 : FΓ d1 = Bool}
    {hd2 : FΓ d2 = Bool} {self next : FLab} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (hp : fProg self = copy2B src d1 d2 hsrc hd1 hd2 self next)
    (v : FState) (S : ∀ j, List (FΓ j)) :
    Run fProg ((S src).length + 1) ⟨some self, v, S⟩
      ⟨some next, { v with b1 := none },
        update (update (update S src []) d1
            ((S src).reverse.map (fun x => hd1.symm ▸ (hsrc ▸ x)) ++ S d1))
          d2 ((S src).reverse.map (fun x => hd2.symm ▸ (hsrc ▸ x)) ++ S d2)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some next, { v with b1 := none },
          update (update (update S src []) d1 (S d1)) d2 (S d2)⟩ := by
      rw [hp]
      have hup1 : update S src [] = S := by rw [← hxs, update_eq_self]
      rw [hup1, update_eq_self, update_eq_self]
      simp [copy2B, hxs]
    simpa [hxs] using Run.single hstep
  | cons x xs ih =>
    let S1 := update (update (update S src xs) d1 ((hd1.symm ▸ (hsrc ▸ x)) :: S d1))
      d2 ((hd2.symm ▸ (hsrc ▸ x)) :: S d2)
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some self, { v with b1 := some (hsrc ▸ x) }, S1⟩ := by
      rw [hp]
      simp [copy2B, hxs, S1, h1.symm, h2.symm, h12.symm]
    have hr1 : Run fProg 1 ⟨some self, v, S⟩
        ⟨some self, { v with b1 := some (hsrc ▸ x) }, S1⟩ := Run.single hstep
    have hS1src : S1 src = xs := by simp [S1, h1, h2]
    have hr2 := ih { v with b1 := some (hsrc ▸ x) } S1 hS1src
    have hS1up :
        update (update (update S1 src []) d1
            (xs.reverse.map (fun y => hd1.symm ▸ (hsrc ▸ y)) ++ S1 d1))
          d2 (xs.reverse.map (fun y => hd2.symm ▸ (hsrc ▸ y)) ++ S1 d2) =
        update (update (update S src []) d1
            ((x :: xs).reverse.map (fun y => hd1.symm ▸ (hsrc ▸ y)) ++ S d1))
          d2 ((x :: xs).reverse.map (fun y => hd2.symm ▸ (hsrc ▸ y)) ++ S d2) := by
      funext j
      by_cases hj2 : j = d2
      · subst hj2
        simp [S1]
      · by_cases hj1 : j = d1
        · subst hj1
          simp [S1, h12]
        · by_cases hjs : j = src
          · subst hjs
            simp [S1, h1, h2]
          · simp [S1, hj2, hj1, hjs]
    rw [hS1up] at hr2
    exact (hr1.trans hr2).of_eq (by simp [Nat.add_comm])

private lemma eqRec_symm_eqRec {α β : Type} (h : α = β) (y : α) :
    (h.symm ▸ (h ▸ y : β) : α) = y := by
  cases h; rfl

private lemma stripB_run {k : FK} {hk : FΓ k = Bool} {self next : FLab}
    (hp : fProg self = stripB k hk self next)
    (v : FState) (S : ∀ j, List (FΓ j)) :
    ∃ t ≤ (S k).length + 1, ∃ v',
      Run fProg t ⟨some self, v, S⟩
        ⟨some next, v', update S k ((stripLeadFalse ((S k).map (hk ▸ ·))).map (hk.symm ▸ ·))⟩ ∧
      v'.flag = v.flag ∧ v'.rAdd = v.rAdd ∧ v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧
        v'.rSqrt = v.rSqrt := by
  generalize hxs : S k = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨1, by simp, { v with b1 := none }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some next, { v with b1 := none }, update S k []⟩ := by
      rw [hp]
      simp [stripB, hxs]
    simpa [stripLeadFalse] using Run.single hstep
  | cons x xs ih =>
    cases hbx : (hk ▸ x : Bool) with
    | true =>
      refine ⟨1, by simp, { v with b1 := some true }, ?_, rfl, rfl, rfl, rfl, rfl⟩
      have hstep : TM2.stepAux (fProg self) v S =
          ⟨some next, { v with b1 := some true }, S⟩ := by
        rw [hp]
        simp [stripB, hxs, hbx]
      have hcast : ∀ y : FΓ k, (hk.symm ▸ (hk ▸ y : Bool) : FΓ k) = y := eqRec_symm_eqRec hk
      have hup : update S k ((stripLeadFalse ((x :: xs).map (hk ▸ ·))).map (hk.symm ▸ ·)) = S := by
        have hmap : ∀ l : List (FΓ k), (l.map (hk ▸ ·)).map (hk.symm ▸ ·) = l := by
          intro l
          induction l with
          | nil => rfl
          | cons a as ihl => simp [hcast, ihl]
        simp only [List.map_cons, hbx, stripLeadFalse]
        rw [← hbx, hcast, hmap, ← hxs, update_eq_self]
      rw [hup]
      exact Run.single hstep
    | false =>
      have hstep : TM2.stepAux (fProg self) v S =
          ⟨some self, { v with b1 := some false }, update S k xs⟩ := by
        rw [hp]
        simp [stripB, hxs, hbx]
      have hr1 : Run fProg 1 ⟨some self, v, S⟩
          ⟨some self, { v with b1 := some false }, update S k xs⟩ := Run.single hstep
      obtain ⟨t, ht, v', hr2, hf, hra, hrs, hrm, hrq⟩ :=
        ih { v with b1 := some false } (update S k xs) (by simp)
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, hf, hra, hrs, hrm, hrq⟩
      have hup : update (update S k xs) k
          ((stripLeadFalse (xs.map (hk ▸ ·))).map (hk.symm ▸ ·)) =
          update S k ((stripLeadFalse ((x :: xs).map (hk ▸ ·))).map (hk.symm ▸ ·)) := by
        simp [hbx, stripLeadFalse, update_idem]
      rw [hup] at hr2
      exact (hr1.trans hr2).of_eq (Nat.add_comm 1 t)

private lemma emitOut_run {src : FK} {hsrc : FΓ src = Bool} {tag : Bool → Bool ⊕ Bool}
    {self next : FLab} (hne : src ≠ .out)
    (hp : fProg self = emitOut src hsrc tag self next)
    (v : FState) (S : ∀ j, List (FΓ j)) :
    Run fProg ((S src).length + 1) ⟨some self, v, S⟩
      ⟨some next, { v with b1 := none },
        update (update S src []) .out
          (((S src).map (hsrc ▸ ·)).reverse.map tag ++ S .out)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some next, { v with b1 := none }, update (update S src []) .out (S .out)⟩ := by
      rw [hp]
      have hup1 : update S src [] = S := by rw [← hxs, update_eq_self]
      rw [hup1, update_eq_self]
      simp [emitOut, hxs]
    simpa [hxs] using Run.single hstep
  | cons x xs ih =>
    let S1 := update (update S src xs) .out (tag (hsrc ▸ x) :: S .out)
    have hstep : TM2.stepAux (fProg self) v S =
        ⟨some self, { v with b1 := some (hsrc ▸ x) }, S1⟩ := by
      rw [hp]
      simp [emitOut, hxs, S1, hne.symm]
    have hr1 : Run fProg 1 ⟨some self, v, S⟩
        ⟨some self, { v with b1 := some (hsrc ▸ x) }, S1⟩ := Run.single hstep
    have hS1src : S1 src = xs := by simp [S1, hne]
    have hr2 := ih { v with b1 := some (hsrc ▸ x) } S1 hS1src
    have hS1up : update (update S1 src []) .out
        ((xs.map (hsrc ▸ ·)).reverse.map tag ++ S1 .out) =
        update (update S src []) .out
          (((x :: xs).map (hsrc ▸ ·)).reverse.map tag ++ S .out) := by
      funext j
      by_cases hjo : j = .out
      · subst hjo
        simp [S1]
      · by_cases hjs : j = src
        · subst hjs
          simp [S1, hne]
        · simp [S1, hjo, hjs]
    rw [hS1up] at hr2
    exact (hr1.trans hr2).of_eq (by simp [Nat.add_comm])

/-! ### Part 4: Arithmetic subroutine `Run` lemmas -/

private lemma addLoop_run (v : FState) (S : ∀ j, List (FΓ j)) :
    ∃ t ≤ max (S .sAddA).length (S .sAddB).length + 2, ∃ v',
      Run fProg t ⟨some .addLoop, v, S⟩
        ⟨some .addRev, v',
          update (update (update S .sAddA []) .sAddB []) .sTmp
            (addBitsRev v.flag (S .sAddA) (S .sAddB) (S .sTmp))⟩ ∧
      v'.rAdd = v.rAdd ∧ v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧ v'.rSqrt = v.rSqrt := by
  generalize ha : S .sAddA = a
  generalize hb : S .sAddB = b
  induction a generalizing b v S with
  | nil =>
    induction b generalizing v S with
    | nil =>
      cases hf : v.flag with
      | false =>
        refine ⟨1, by simp, { v with b1 := none, b2 := none }, ?_, rfl, rfl, rfl, rfl⟩
        have hstep : TM2.stepAux (fProg .addLoop) v S =
            ⟨some .addRev, { v with b1 := none, b2 := none },
              update (update (update S .sAddA []) .sAddB []) .sTmp (S .sTmp)⟩ := by
          simp [fProg, ha, hb, hf]
        simpa [addBitsRev, hf] using Run.single hstep
      | true =>
        let v1 : FState := { v with flag := false, b1 := none, b2 := none }
        let S1 := update (update (update S .sAddA []) .sAddB []) .sTmp (true :: S .sTmp)
        have hstep1 : TM2.stepAux (fProg .addLoop) v S = ⟨some .addLoop, v1, S1⟩ := by
          have hupA : update S .sAddA [] = S := by rw [← ha, update_eq_self]
          have hupB : update S .sAddB [] = S := by rw [← hb, update_eq_self]
          simp [fProg, ha, hb, hf, v1, S1, hupA, hupB]
        have hstep2 : TM2.stepAux (fProg .addLoop) v1 S1 = ⟨some .addRev, v1, S1⟩ := by
          have hS1A : S1 .sAddA = [] := by simp [S1]
          have hS1B : S1 .sAddB = [] := by simp [S1]
          have hup1 : update S1 .sAddA [] = S1 := by rw [← hS1A, update_eq_self]
          have hup2 : update S1 .sAddB [] = S1 := by rw [← hS1B, update_eq_self]
          simp [fProg, v1, hS1A, hS1B, hup1, hup2]
        refine ⟨2, by simp, v1, ?_, rfl, rfl, rfl, rfl⟩
        simpa [addBitsRev, hf, S1] using (Run.single hstep1).trans (Run.single hstep2)
    | cons y ys ihb =>
      let s := 0 + y.toNat + v.flag.toNat
      let v1 : FState := { v with flag := decide (2 ≤ s), b1 := none, b2 := some y }
      let S1 := update (update (update S .sAddA []) .sAddB ys) .sTmp
        (decide (s % 2 = 1) :: S .sTmp)
      have hstep : TM2.stepAux (fProg .addLoop) v S = ⟨some .addLoop, v1, S1⟩ := by
        simp [fProg, ha, hb, v1, S1, s]
      obtain ⟨t, ht, v', hr2, hra, hrs, hrm, hrq⟩ := ihb v1 S1 (by simp [S1]) (by simp [S1])
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, hra, hrs, hrm, hrq⟩
      have hS1eq : update (update (update S1 .sAddA []) .sAddB []) .sTmp
          (addBitsRev v1.flag [] ys (S1 .sTmp)) =
          update (update (update S .sAddA []) .sAddB []) .sTmp
            (addBitsRev v.flag [] (y :: ys) (S .sTmp)) := by
        funext j
        by_cases hjt : j = .sTmp
        · subst hjt; simp [S1, v1, s, addBitsRev]
        · by_cases hjb : j = .sAddB
          · subst hjb; simp [S1]
          · by_cases hja : j = .sAddA
            · subst hja; simp [S1]
            · simp [S1, hjt, hjb, hja]
      rw [hS1eq] at hr2
      exact ((Run.single hstep).trans hr2).of_eq (Nat.add_comm 1 t)
  | cons x xs iha =>
    cases b with
    | nil =>
      let s := x.toNat + 0 + v.flag.toNat
      let v1 : FState := { v with flag := decide (2 ≤ s), b1 := some x, b2 := none }
      let S1 := update (update (update S .sAddA xs) .sAddB []) .sTmp
        (decide (s % 2 = 1) :: S .sTmp)
      have hstep : TM2.stepAux (fProg .addLoop) v S = ⟨some .addLoop, v1, S1⟩ := by
        simp [fProg, ha, hb, v1, S1, s]
      obtain ⟨t, ht, v', hr2, hra, hrs, hrm, hrq⟩ := iha v1 S1 (by simp [S1]) [] (by simp [S1])
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, hra, hrs, hrm, hrq⟩
      have hS1eq : update (update (update S1 .sAddA []) .sAddB []) .sTmp
          (addBitsRev v1.flag xs [] (S1 .sTmp)) =
          update (update (update S .sAddA []) .sAddB []) .sTmp
            (addBitsRev v.flag (x :: xs) [] (S .sTmp)) := by
        funext j
        by_cases hjt : j = .sTmp
        · subst hjt; simp [S1, v1, s, addBitsRev]
        · by_cases hjb : j = .sAddB
          · subst hjb; simp [S1]
          · by_cases hja : j = .sAddA
            · subst hja; simp [S1]
            · simp [S1, hjt, hjb, hja]
      rw [hS1eq] at hr2
      exact ((Run.single hstep).trans hr2).of_eq (Nat.add_comm 1 t)
    | cons y ys =>
      let s := x.toNat + y.toNat + v.flag.toNat
      let v1 : FState := { v with flag := decide (2 ≤ s), b1 := some x, b2 := some y }
      let S1 := update (update (update S .sAddA xs) .sAddB ys) .sTmp
        (decide (s % 2 = 1) :: S .sTmp)
      have hstep : TM2.stepAux (fProg .addLoop) v S = ⟨some .addLoop, v1, S1⟩ := by
        simp [fProg, ha, hb, v1, S1, s]
      obtain ⟨t, ht, v', hr2, hra, hrs, hrm, hrq⟩ := iha v1 S1 (by simp [S1]) ys (by simp [S1])
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, hra, hrs, hrm, hrq⟩
      have hS1eq : update (update (update S1 .sAddA []) .sAddB []) .sTmp
          (addBitsRev v1.flag xs ys (S1 .sTmp)) =
          update (update (update S .sAddA []) .sAddB []) .sTmp
            (addBitsRev v.flag (x :: xs) (y :: ys) (S .sTmp)) := by
        funext j
        by_cases hjt : j = .sTmp
        · subst hjt; simp [S1, v1, s, addBitsRev]
        · by_cases hjb : j = .sAddB
          · subst hjb; simp [S1]
          · by_cases hja : j = .sAddA
            · subst hja; simp [S1]
            · simp [S1, hjt, hjb, hja]
      rw [hS1eq] at hr2
      exact ((Run.single hstep).trans hr2).of_eq (Nat.add_comm 1 t)

private lemma doAdd_run (v : FState) (S : ∀ j, List (FΓ j))
    (hTmp : S .sTmp = []) (hRes : S .sAddRes = []) :
    ∃ t ≤ 2 * max (S .sAddA).length (S .sAddB).length + 5, ∃ v',
      Run fProg t ⟨some .addLoop, v, S⟩
        ⟨some (retAddLab v.rAdd), v',
          update (update (update S .sAddA []) .sAddB []) .sAddRes
            (addBits v.flag (S .sAddA) (S .sAddB))⟩ ∧
      v'.rAdd = v.rAdd ∧ v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧ v'.rSqrt = v.rSqrt := by
  obtain ⟨t1, ht1, v1, hr1, hra, hrs, hrm, hrq⟩ := addLoop_run v S
  let S1 := update (update (update S .sAddA []) .sAddB []) .sTmp
    (addBitsRev v.flag (S .sAddA) (S .sAddB) (S .sTmp))
  have hr2 := revB_run (src := .sTmp) (dst := .sAddRes) (hsrc := rfl) (hdst := rfl)
    (self := .addRev) (next := .addDone)
    (by decide) rfl v1 S1
  have hr3 : Run fProg 1 ⟨some .addDone, { v1 with b1 := none },
      update (update S1 .sTmp []) .sAddRes
        ((S1 .sTmp).reverse.map id ++ S1 .sAddRes)⟩
      ⟨some (retAddLab v.rAdd), { v1 with b1 := none },
        update (update S1 .sTmp []) .sAddRes
          ((S1 .sTmp).reverse.map id ++ S1 .sAddRes)⟩ :=
    Run.single (by simp [fProg, hra])
  have hlen : (S1 .sTmp).length ≤ max (S .sAddA).length (S .sAddB).length + 1 := by
    have h := (addBitsRev_spec v.flag (S .sAddA) (S .sAddB) []).2
    simpa [S1, hTmp] using h
  have hSeq : update (update S1 .sTmp []) .sAddRes
      ((S1 .sTmp).reverse.map id ++ S1 .sAddRes) =
      update (update (update S .sAddA []) .sAddB []) .sAddRes
        (addBits v.flag (S .sAddA) (S .sAddB)) := by
    funext j
    by_cases hjr : j = .sAddRes
    · subst hjr; simp [S1, hTmp, hRes, addBits]
    · by_cases hjt : j = .sTmp
      · subst hjt; simp [S1, hTmp]
      · by_cases hjb : j = .sAddB
        · subst hjb; simp [S1]
        · by_cases hja : j = .sAddA
          · subst hja; simp [S1]
          · simp [S1, hjr, hjt, hjb, hja]
  refine ⟨t1 + ((S1 .sTmp).length + 1) + 1, by omega, { v1 with b1 := none }, ?_,
    hra, hrs, hrm, hrq⟩
  rw [← hSeq]
  exact (hr1.trans hr2).trans hr3

private lemma subLoop_run (v : FState) (S : ∀ j, List (FΓ j)) :
    ∃ t ≤ max (S .sSubA).length (S .sSubB).length + 1, ∃ v',
      Run fProg t ⟨some .subLoop, v, S⟩
        ⟨some .subRev, v',
          update (update (update S .sSubA []) .sSubB []) .sTmp
            (subBitsRev v.flag (S .sSubA) (S .sSubB) (S .sTmp)).2⟩ ∧
      v'.flag = (subBitsRev v.flag (S .sSubA) (S .sSubB) (S .sTmp)).1 ∧
      v'.rAdd = v.rAdd ∧ v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧ v'.rSqrt = v.rSqrt := by
  generalize ha : S .sSubA = a
  generalize hb : S .sSubB = b
  induction a generalizing b v S with
  | nil =>
    induction b generalizing v S with
    | nil =>
      refine ⟨1, by simp, { v with b1 := none, b2 := none }, ?_,
        by simp [subBitsRev], rfl, rfl, rfl, rfl⟩
      have hstep : TM2.stepAux (fProg .subLoop) v S =
          ⟨some .subRev, { v with b1 := none, b2 := none },
            update (update (update S .sSubA []) .sSubB []) .sTmp (S .sTmp)⟩ := by
        simp [fProg, ha, hb]
      simpa [subBitsRev] using Run.single hstep
    | cons y ys ihb =>
      let av := (0 : ℕ)
      let bv := y.toNat + v.flag.toNat
      let nbw := decide (av < bv)
      let bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
      let v1 : FState := { v with flag := nbw, b1 := none, b2 := some y }
      let S1 := update (update (update S .sSubA []) .sSubB ys) .sTmp (bit :: S .sTmp)
      have hstep : TM2.stepAux (fProg .subLoop) v S = ⟨some .subLoop, v1, S1⟩ := by
        simp [fProg, ha, hb, v1, S1, av, bv, nbw, bit]
      obtain ⟨t, ht, v', hr2, hf, hra, hrs, hrm, hrq⟩ := ihb v1 S1 (by simp [S1]) (by simp [S1])
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, ?_, hra, hrs, hrm, hrq⟩
      · have hS1eq : update (update (update S1 .sSubA []) .sSubB []) .sTmp
            (subBitsRev v1.flag [] ys (S1 .sTmp)).2 =
            update (update (update S .sSubA []) .sSubB []) .sTmp
              (subBitsRev v.flag [] (y :: ys) (S .sTmp)).2 := by
          funext j
          by_cases hjt : j = .sTmp
          · subst hjt; simp [S1, v1, av, bv, nbw, bit, subBitsRev]
          · by_cases hjb : j = .sSubB
            · subst hjb; simp [S1]
            · by_cases hja : j = .sSubA
              · subst hja; simp [S1]
              · simp [S1, hjt, hjb, hja]
        rw [hS1eq] at hr2
        exact ((Run.single hstep).trans hr2).of_eq (Nat.add_comm 1 t)
      · simpa [S1, v1, av, bv, nbw, bit, subBitsRev] using hf
  | cons x xs iha =>
    cases b with
    | nil =>
      let av := x.toNat
      let bv := (0 : ℕ) + v.flag.toNat
      let nbw := decide (av < bv)
      let bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
      let v1 : FState := { v with flag := nbw, b1 := some x, b2 := none }
      let S1 := update (update (update S .sSubA xs) .sSubB []) .sTmp (bit :: S .sTmp)
      have hstep : TM2.stepAux (fProg .subLoop) v S = ⟨some .subLoop, v1, S1⟩ := by
        simp [fProg, ha, hb, v1, S1, av, bv, nbw, bit]
      obtain ⟨t, ht, v', hr2, hf, hra, hrs, hrm, hrq⟩ :=
        iha v1 S1 (by simp [S1]) [] (by simp [S1])
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, ?_, hra, hrs, hrm, hrq⟩
      · have hS1eq : update (update (update S1 .sSubA []) .sSubB []) .sTmp
            (subBitsRev v1.flag xs [] (S1 .sTmp)).2 =
            update (update (update S .sSubA []) .sSubB []) .sTmp
              (subBitsRev v.flag (x :: xs) [] (S .sTmp)).2 := by
          funext j
          by_cases hjt : j = .sTmp
          · subst hjt; simp [S1, v1, av, bv, nbw, bit, subBitsRev]
          · by_cases hjb : j = .sSubB
            · subst hjb; simp [S1]
            · by_cases hja : j = .sSubA
              · subst hja; simp [S1]
              · simp [S1, hjt, hjb, hja]
        rw [hS1eq] at hr2
        exact ((Run.single hstep).trans hr2).of_eq (Nat.add_comm 1 t)
      · simpa [S1, v1, av, bv, nbw, bit, subBitsRev] using hf
    | cons y ys =>
      let av := x.toNat
      let bv := y.toNat + v.flag.toNat
      let nbw := decide (av < bv)
      let bit := decide ((if av < bv then av + 2 - bv else av - bv) = 1)
      let v1 : FState := { v with flag := nbw, b1 := some x, b2 := some y }
      let S1 := update (update (update S .sSubA xs) .sSubB ys) .sTmp (bit :: S .sTmp)
      have hstep : TM2.stepAux (fProg .subLoop) v S = ⟨some .subLoop, v1, S1⟩ := by
        simp [fProg, ha, hb, v1, S1, av, bv, nbw, bit]
      obtain ⟨t, ht, v', hr2, hf, hra, hrs, hrm, hrq⟩ :=
        iha v1 S1 (by simp [S1]) ys (by simp [S1])
      refine ⟨t + 1, by simp at ht ⊢; omega, v', ?_, ?_, hra, hrs, hrm, hrq⟩
      · have hS1eq : update (update (update S1 .sSubA []) .sSubB []) .sTmp
            (subBitsRev v1.flag xs ys (S1 .sTmp)).2 =
            update (update (update S .sSubA []) .sSubB []) .sTmp
              (subBitsRev v.flag (x :: xs) (y :: ys) (S .sTmp)).2 := by
          funext j
          by_cases hjt : j = .sTmp
          · subst hjt; simp [S1, v1, av, bv, nbw, bit, subBitsRev]
          · by_cases hjb : j = .sSubB
            · subst hjb; simp [S1]
            · by_cases hja : j = .sSubA
              · subst hja; simp [S1]
              · simp [S1, hjt, hjb, hja]
        rw [hS1eq] at hr2
        exact ((Run.single hstep).trans hr2).of_eq (Nat.add_comm 1 t)
      · simpa [S1, v1, av, bv, nbw, bit, subBitsRev] using hf

private lemma doSub_run (v : FState) (S : ∀ j, List (FΓ j))
    (hflag : v.flag = false) (hTmp : S .sTmp = []) (hRes : S .sSubRes = []) :
    ∃ t ≤ 2 * max (S .sSubA).length (S .sSubB).length + 4, ∃ v',
      Run fProg t ⟨some .subLoop, v, S⟩
        ⟨some (retSubLab v.rSub), v',
          update (update (update S .sSubA []) .sSubB []) .sSubRes
            (subBits (S .sSubA) (S .sSubB)).2⟩ ∧
      v'.flag = (subBits (S .sSubA) (S .sSubB)).1 ∧
      v'.rAdd = v.rAdd ∧ v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧ v'.rSqrt = v.rSqrt := by
  obtain ⟨t1, ht1, v1, hr1, hf, hra, hrs, hrm, hrq⟩ := subLoop_run v S
  let S1 := update (update (update S .sSubA []) .sSubB []) .sTmp
    (subBitsRev v.flag (S .sSubA) (S .sSubB) (S .sTmp)).2
  have hr2 := revB_run (src := .sTmp) (dst := .sSubRes) (hsrc := rfl) (hdst := rfl)
    (self := .subRev) (next := .subDone)
    (by decide) rfl v1 S1
  have hr3 : Run fProg 1 ⟨some .subDone, { v1 with b1 := none },
      update (update S1 .sTmp []) .sSubRes ((S1 .sTmp).reverse.map id ++ S1 .sSubRes)⟩
      ⟨some (retSubLab v.rSub), { v1 with b1 := none },
        update (update S1 .sTmp []) .sSubRes ((S1 .sTmp).reverse.map id ++ S1 .sSubRes)⟩ :=
    Run.single (by simp [fProg, hrs])
  have hlen : (S1 .sTmp).length = max (S .sSubA).length (S .sSubB).length := by
    have h := (subBitsRev_spec v.flag (S .sSubA) (S .sSubB) []).2.2
    simpa [S1, hTmp] using h
  have hSeq : update (update S1 .sTmp []) .sSubRes
      ((S1 .sTmp).reverse.map id ++ S1 .sSubRes) =
      update (update (update S .sSubA []) .sSubB []) .sSubRes
        (subBits (S .sSubA) (S .sSubB)).2 := by
    funext j
    by_cases hjr : j = .sSubRes
    · subst hjr; simp [S1, hTmp, hRes, hflag, subBits]
    · by_cases hjt : j = .sTmp
      · subst hjt; simp [S1, hTmp]
      · by_cases hjb : j = .sSubB
        · subst hjb; simp [S1]
        · by_cases hja : j = .sSubA
          · subst hja; simp [S1]
          · simp [S1, hjr, hjt, hjb, hja]
  refine ⟨t1 + ((S1 .sTmp).length + 1) + 1, by omega, { v1 with b1 := none }, ?_,
    by simpa [hflag, hTmp, subBits] using hf, hra, hrs, hrm, hrq⟩
  rw [← hSeq]
  exact (hr1.trans hr2).trans hr3

private lemma doMulLoop_run (v : FState) (S : ∀ j, List (FΓ j))
    (hAddA : S .sAddA = []) (hAddB : S .sAddB = []) (hAddRes : S .sAddRes = [])
    (hTmp : S .sTmp = []) (hTmp2 : S .sTmp2 = []) :
    ∃ t ≤ ((S .sMulA).length + 1) *
        (12 * (max (S .sMulRes).length (S .sMulB).length + (S .sMulA).length) + 20),
      ∃ v',
        Run fProg t ⟨some .mulLoop, v, S⟩
          ⟨some (retMulLab v.rMul), v',
            update (update (update S .sMulA []) .sMulB []) .sMulRes
              (mulBitsLoop (S .sMulA) (S .sMulB) (S .sMulRes))⟩ ∧
        v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧ v'.rSqrt = v.rSqrt := by
  generalize ha : S .sMulA = a
  induction a generalizing v S with
  | nil =>
    have hr1 : Run fProg 1 ⟨some .mulLoop, v, S⟩
        ⟨some .mulCleanB, { v with b1 := none }, update S .sMulA []⟩ :=
      Run.single (by simp [fProg, ha])
    have hr2 := clearB_run (k := .sMulB) (hk := rfl) (self := .mulCleanB) (next := .mulDone)
      rfl { v with b1 := none } (update S .sMulA [])
    have hr3 : Run fProg 1
        ⟨some .mulDone, { v with b1 := none }, update (update S .sMulA []) .sMulB []⟩
        ⟨some (retMulLab v.rMul), { v with b1 := none },
          update (update S .sMulA []) .sMulB []⟩ :=
      Run.single (by simp [fProg])
    have hSeq : update (update S .sMulA []) .sMulB [] =
        update (update (update S .sMulA []) .sMulB []) .sMulRes
          (mulBitsLoop [] (S .sMulB) (S .sMulRes)) := by
      funext j
      by_cases hjr : j = .sMulRes
      · subst hjr; simp [mulBitsLoop]
      · simp [hjr]
    refine ⟨1 + ((update S .sMulA [] .sMulB).length + 1) + 1, ?_,
      { v with b1 := none }, ?_, rfl, rfl, rfl⟩
    · simp only [List.length_nil, zero_add, one_mul, update_of_ne (by decide : FK.sMulB ≠ .sMulA)]
      omega
    · rw [← hSeq]
      exact (hr1.trans hr2).trans hr3
  | cons bit xs ih =>
    cases bit with
    | false =>
      let v1 : FState := { v with b1 := some false }
      let S1 := update S .sMulA xs
      have hr1 : Run fProg 1 ⟨some .mulLoop, v, S⟩ ⟨some .mulShiftB, v1, S1⟩ :=
        Run.single (by simp [fProg, ha, v1, S1])
      let S2 := update S1 .sMulB (false :: S .sMulB)
      have hr2 : Run fProg 1 ⟨some .mulShiftB, v1, S1⟩ ⟨some .mulLoop, v1, S2⟩ :=
        Run.single (by simp [fProg, S1, S2])
      obtain ⟨t, ht, v', hr3, hrs, hrm, hrq⟩ := ih v1 S2
        (by simp [S2, S1, hAddA]) (by simp [S2, S1, hAddB]) (by simp [S2, S1, hAddRes])
        (by simp [S2, S1, hTmp]) (by simp [S2, S1, hTmp2]) (by simp [S2, S1])
      have hS2eq : update (update (update S2 .sMulA []) .sMulB []) .sMulRes
          (mulBitsLoop xs (S2 .sMulB) (S2 .sMulRes)) =
          update (update (update S .sMulA []) .sMulB []) .sMulRes
            (mulBitsLoop (false :: xs) (S .sMulB) (S .sMulRes)) := by
        funext j
        by_cases hjr : j = .sMulRes
        · subst hjr; simp [S2, S1, mulBitsLoop]
        · by_cases hjb : j = .sMulB
          · subst hjb; simp [S2, S1]
          · by_cases hja : j = .sMulA
            · subst hja; simp [S2, S1]
            · simp [S2, S1, hjr, hjb, hja]
      rw [hS2eq] at hr3
      refine ⟨1 + 1 + t, ?_, v', (hr1.trans hr2).trans hr3, hrs, hrm, hrq⟩
      have hS2R : S2 .sMulRes = S .sMulRes := by simp [S2, S1]
      have hS2B : S2 .sMulB = false :: S .sMulB := by simp [S2]
      rw [hS2R, hS2B] at ht
      simp only [List.length_cons] at ht ⊢
      set K := 12 * (max (S .sMulRes).length (S .sMulB).length + (xs.length + 1)) + 20
      have ht' : t ≤ (xs.length + 1) * K := le_trans ht (Nat.mul_le_mul_left _ (by omega))
      have hK : 20 ≤ K := by omega
      have hexp : (xs.length + 1 + 1) * K = (xs.length + 1) * K + K := by ring
      omega
    | true =>
      let v1 : FState := { v with b1 := some true }
      let S1 := update S .sMulA xs
      have hr1 : Run fProg 1 ⟨some .mulLoop, v, S⟩ ⟨some .mulCopyB1, v1, S1⟩ :=
        Run.single (by simp [fProg, ha, v1, S1])
      -- Copy sMulB -> sAddB preserving sMulB
      have hr2 := copy2B_run (src := .sMulB) (d1 := .sTmp) (d2 := .sTmp2)
        (self := .mulCopyB1) (next := .mulCopyB2)
        (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v1 S1
      let S2 := update (update (update S1 .sMulB []) .sTmp ((S .sMulB).reverse))
        .sTmp2 ((S .sMulB).reverse)
      have hS2 : update (update (update S1 .sMulB []) .sTmp
            ((S1 .sMulB).reverse.map id ++ S1 .sTmp))
          .sTmp2 ((S1 .sMulB).reverse.map id ++ S1 .sTmp2) = S2 := by
        simp [S1, S2, hTmp, hTmp2]
      simp only [List.map_id, List.map_id'] at hS2 hr2
      rw [hS2] at hr2
      have hr3 := revB_run (src := .sTmp) (dst := .sMulB) (hsrc := rfl) (hdst := rfl)
        (self := .mulCopyB2) (next := .mulCopyB3)
        (by decide) rfl { v1 with b1 := none } S2
      let S3 := update (update S2 .sTmp []) .sMulB (S .sMulB)
      have hS3 : update (update S2 .sTmp []) .sMulB
          ((S2 .sTmp).reverse.map id ++ S2 .sMulB) = S3 := by
        simp [S2, S3]
      simp only [List.map_id, List.map_id'] at hS3 hr3
      rw [hS3] at hr3
      have hr4 := revB_run (src := .sTmp2) (dst := .sAddB) (hsrc := rfl) (hdst := rfl)
        (self := .mulCopyB3) (next := .mulMoveAcc1)
        (by decide) rfl { v1 with b1 := none } S3
      let S4 := update (update S3 .sTmp2 []) .sAddB (S .sMulB)
      have hS4 : update (update S3 .sTmp2 []) .sAddB
          ((S3 .sTmp2).reverse.map id ++ S3 .sAddB) = S4 := by
        simp [S3, S2, S1, S4, hAddB]
      simp only [List.map_id, List.map_id'] at hS4 hr4
      rw [hS4] at hr4
      -- Move sMulRes -> sAddA
      have hr5 := revB_run (src := .sMulRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
        (self := .mulMoveAcc1) (next := .mulMoveAcc2)
        (by decide) rfl { v1 with b1 := none } S4
      let S5 := update (update S4 .sMulRes []) .sTmp (S .sMulRes).reverse
      have hS5 : update (update S4 .sMulRes []) .sTmp
          ((S4 .sMulRes).reverse.map id ++ S4 .sTmp) = S5 := by
        simp [S4, S3, S2, S1, S5]
      simp only [List.map_id, List.map_id'] at hS5 hr5
      rw [hS5] at hr5
      have hr6 := revB_run (src := .sTmp) (dst := .sAddA) (hsrc := rfl) (hdst := rfl)
        (self := .mulMoveAcc2) (next := .mulCallAdd)
        (by decide) rfl { v1 with b1 := none } S5
      let S6 := update (update S5 .sTmp []) .sAddA (S .sMulRes)
      have hS6 : update (update S5 .sTmp []) .sAddA
          ((S5 .sTmp).reverse.map id ++ S5 .sAddA) = S6 := by
        simp [S5, S4, S3, S2, S1, S6, hAddA]
      simp only [List.map_id, List.map_id'] at hS6 hr6
      rw [hS6] at hr6
      -- Call add
      let v6 : FState := { v1 with flag := false, b1 := none, rAdd := 0 }
      have hr7 : Run fProg 1 ⟨some .mulCallAdd, { v1 with b1 := none }, S6⟩
          ⟨some .addLoop, v6, S6⟩ := Run.single (by simp [fProg, v6])
      obtain ⟨tAdd, htAdd, v7, hr8, _, hrs7, hrm7, hrq7⟩ :=
        doAdd_run v6 S6 (by simp [S6]) (by simp [S6, S5, S4, S3, S2, S1, hAddRes])
      let acc' := addBits false (S .sMulRes) (S .sMulB)
      let S7 := update (update (update S6 .sAddA []) .sAddB []) .sAddRes acc'
      have hS7 : update (update (update S6 .sAddA []) .sAddB []) .sAddRes
          (addBits v6.flag (S6 .sAddA) (S6 .sAddB)) = S7 := by
        simp [S7, S6, S5, S4, v6, acc']
      rw [hS7] at hr8
      -- Move sAddRes -> sMulRes
      have hr9 := revB_run (src := .sAddRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
        (self := .mulAfterAdd) (next := .mulAfterAdd2)
        (by decide) rfl v7 S7
      let S8 := update (update S7 .sAddRes []) .sTmp acc'.reverse
      have hS8 : update (update S7 .sAddRes []) .sTmp
          ((S7 .sAddRes).reverse.map id ++ S7 .sTmp) = S8 := by
        simp [S8, S7, S6]
      simp only [List.map_id, List.map_id'] at hS8 hr9
      rw [hS8] at hr9
      have hr10 := revB_run (src := .sTmp) (dst := .sMulRes) (hsrc := rfl) (hdst := rfl)
        (self := .mulAfterAdd2) (next := .mulShiftB)
        (by decide) rfl { v7 with b1 := none } S8
      let S9 := update (update S8 .sTmp []) .sMulRes acc'
      have hS9 : update (update S8 .sTmp []) .sMulRes
          ((S8 .sTmp).reverse.map id ++ S8 .sMulRes) = S9 := by
        simp [S9, S8, S7, S6, S5]
      simp only [List.map_id, List.map_id'] at hS9 hr10
      rw [hS9] at hr10
      -- Shift sMulB
      let S10 := update S9 .sMulB (false :: S .sMulB)
      have hr11 : Run fProg 1 ⟨some .mulShiftB, { v7 with b1 := none }, S9⟩
          ⟨some .mulLoop, { v7 with b1 := none }, S10⟩ := by
        have hS9B : S9 .sMulB = S .sMulB := by simp [S9, S8, S7, S6, S5, S4, S3]
        exact Run.single (by simp [fProg, S10, hS9B])
      -- Recurse on xs
      obtain ⟨tRec, htRec, v', hr12, hrs', hrm', hrq'⟩ :=
        ih { v7 with b1 := none } S10
          (by simp [S10, S9, S8, S7])
          (by simp [S10, S9, S8, S7])
          (by simp [S10, S9, S8])
          (by simp [S10, S9])
          (by simp [S10, S9, S8, S7, S6, S5, S4])
          (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1])
      have hS10eq : update (update (update S10 .sMulA []) .sMulB []) .sMulRes
          (mulBitsLoop xs (S10 .sMulB) (S10 .sMulRes)) =
          update (update (update S .sMulA []) .sMulB []) .sMulRes
            (mulBitsLoop (true :: xs) (S .sMulB) (S .sMulRes)) := by
        funext j
        by_cases hjr : j = .sMulRes
        · subst hjr; simp [S10, S9, mulBitsLoop, acc']
        · by_cases hjb : j = .sMulB
          · subst hjb; simp [S10]
          · by_cases hja : j = .sMulA
            · subst hja; simp [S10]
            · by_cases h1 : j = .sTmp
              · subst h1; simp [S10, S9, hTmp]
              · by_cases h2 : j = .sTmp2
                · subst h2; simp [S10, S9, S8, S7, S6, S5, S4, hTmp2]
                · by_cases h3 : j = .sAddA
                  · subst h3; simp [S10, S9, S8, S7, hAddA]
                  · by_cases h4 : j = .sAddB
                    · subst h4; simp [S10, S9, S8, S7, hAddB]
                    · by_cases h5 : j = .sAddRes
                      · subst h5; simp [S10, S9, S8, hAddRes]
                      · simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
                          hjr, hjb, hja, h1, h2, h3, h4, h5]
      rw [hS10eq] at hr12
      have hacc_len : acc'.length ≤ max (S .sMulRes).length (S .sMulB).length + 1 :=
        addBits_length_le false (S .sMulRes) (S .sMulB)
      have hS6A : S6 .sAddA = S .sMulRes := by simp [S6]
      have hS6B : S6 .sAddB = S .sMulB := by simp [S6, S5, S4]
      rw [hS6A, hS6B] at htAdd
      have hS10Res : S10 .sMulRes = acc' := by simp [S10, S9]
      have hS10B : S10 .sMulB = false :: S .sMulB := by simp [S10]
      rw [hS10Res, hS10B] at htRec
      have hrun := ((((((((((hr1.trans hr2).trans hr3).trans hr4).trans hr5).trans hr6).trans
        hr7).trans hr8).trans hr9).trans hr10).trans hr11).trans hr12
      dsimp only at hrun
      rw [hrm7] at hrun
      refine ⟨_, ?_, v', hrun, hrs'.trans hrs7, hrm'.trans hrm7, hrq'.trans hrq7⟩
      simp only [S1, S2, S3, S4, S5, S7, S8, update_self, update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, List.length_reverse, List.length_cons] at htRec ⊢
      have hmax : max acc'.length ((S .sMulB).length + 1) ≤
          max (S .sMulRes).length (S .sMulB).length + 1 := by omega
      have hrle : (S .sMulRes).length ≤ max (S .sMulRes).length (S .sMulB).length := le_max_left _ _
      have hble : (S .sMulB).length ≤ max (S .sMulRes).length (S .sMulB).length := le_max_right _ _
      nlinarith

private lemma doMul_run (v : FState) (S : ∀ j, List (FΓ j))
    (hMulRes : S .sMulRes = [])
    (hAddA : S .sAddA = []) (hAddB : S .sAddB = []) (hAddRes : S .sAddRes = [])
    (hTmp : S .sTmp = []) (hTmp2 : S .sTmp2 = []) :
    ∃ t ≤ ((S .sMulA).length + 1) *
        (12 * ((S .sMulB).length + (S .sMulA).length) + 20),
      ∃ v',
        Run fProg t ⟨some .mulLoop, v, S⟩
          ⟨some (retMulLab v.rMul), v',
            update (update (update S .sMulA []) .sMulB []) .sMulRes
              (mulBits (S .sMulA) (S .sMulB))⟩ ∧
        v'.rSub = v.rSub ∧ v'.rMul = v.rMul ∧ v'.rSqrt = v.rSqrt := by
  obtain ⟨t, ht, v', hr, hrs, hrm, hrq⟩ :=
    doMulLoop_run v S hAddA hAddB hAddRes hTmp hTmp2
  simp only [hMulRes, List.length_nil, Nat.zero_max] at ht
  exact ⟨t, ht, v', by simpa [hMulRes, mulBits] using hr, hrs, hrm, hrq⟩

private lemma sqrtBuildBit_run (v : FState) (S : ∀ j, List (FΓ j)) :
    Run fProg ((S .sTmp2).length + 1) ⟨some .sqrtBuildBit, v, S⟩
      ⟨some .sqrtLoop, { v with b1 := none },
        update (update S .sTmp2 []) .sBit (List.replicate (S .sTmp2).length false ++ S .sBit)⟩ := by
  generalize hxs : S .sTmp2 = xs
  induction xs generalizing v S with
  | nil =>
    exact Run.single (by simp [fProg, hxs])
  | cons x xs ih =>
    let S1 := update (update S .sTmp2 xs) .sBit (false :: S .sBit)
    have hr1 : Run fProg 1 ⟨some .sqrtBuildBit, v, S⟩
        ⟨some .sqrtBuildBit, { v with b1 := some x }, S1⟩ :=
      Run.single (by simp [fProg, hxs, S1])
    have hr2 := ih { v with b1 := some x } S1 (by simp [S1])
    have hS1eq : update (update S1 .sTmp2 []) .sBit
        (List.replicate xs.length false ++ S1 .sBit) =
        update (update S .sTmp2 []) .sBit
          (List.replicate (x :: xs).length false ++ S .sBit) := by
      funext j
      by_cases hjb : j = .sBit
      · subst hjb
        simp only [S1, update_self, List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append]
      · by_cases hjt : j = .sTmp2
        · subst hjt; simp [S1]
        · simp [S1, hjb, hjt]
    rw [hS1eq] at hr2
    exact (hr1.trans hr2).of_eq (by simp [Nat.add_comm])

private lemma doSqrtStep_run (v : FState) (S : ∀ j, List (FΓ j))
    (b0 : Bool) (bt : List Bool) (hBit : S .sBit = b0 :: bt)
    (hCand : S .sCand = []) (hMulA : S .sMulA = []) (hMulB : S .sMulB = [])
    (hMulRes : S .sMulRes = []) (hAddA : S .sAddA = []) (hAddB : S .sAddB = [])
    (hAddRes : S .sAddRes = []) (hSubA : S .sSubA = []) (hSubB : S .sSubB = [])
    (hSubRes : S .sSubRes = []) (hTmp : S .sTmp = []) (hTmp2 : S .sTmp2 = []) :
    ∃ t ≤ 90 * ((S .sX).length + max (S .sR).length (bt.length + 1) + 2) ^ 2 + 60,
      ∃ v',
        Run fProg t ⟨some .sqrtLoop, v, S⟩
          ⟨some .sqrtAfterSubBranch, v', update S .sCand (addBits false (S .sR) (b0 :: bt))⟩ ∧
        v'.flag = (subBits (S .sX)
          (mulBits (addBits false (S .sR) (b0 :: bt)) (addBits false (S .sR) (b0 :: bt)))).1 ∧
        v'.rSqrt = v.rSqrt := by
  let v1 : FState := { v with b1 := some b0 }
  have hr0 : Run fProg 1 ⟨some .sqrtLoop, v, S⟩ ⟨some .sqrtCopyR1, v1, S⟩ :=
    Run.single (by simp [fProg, hBit, v1])
  -- Copy sR -> sAddA
  have hr1 := copy2B_run (src := .sR) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .sqrtCopyR1) (next := .sqrtCopyR2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v1 S
  let S1 := update (update (update S .sR []) .sTmp (S .sR).reverse) .sTmp2 (S .sR).reverse
  have hS1 : update (update (update S .sR []) .sTmp ((S .sR).reverse.map id ++ S .sTmp))
      .sTmp2 ((S .sR).reverse.map id ++ S .sTmp2) = S1 := by simp [S1, hTmp, hTmp2]
  simp only [List.map_id, List.map_id'] at hS1 hr1
  rw [hS1] at hr1
  have hr2 := revB_run (src := .sTmp) (dst := .sR) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtCopyR2) (next := .sqrtCopyR3)
    (by decide) rfl { v1 with b1 := none } S1
  let S2 := update (update S1 .sTmp []) .sR (S .sR)
  have hS2 : update (update S1 .sTmp []) .sR ((S1 .sTmp).reverse.map id ++ S1 .sR) = S2 := by
    simp [S1, S2]
  simp only [List.map_id, List.map_id'] at hS2 hr2
  rw [hS2] at hr2
  have hr3 := revB_run (src := .sTmp2) (dst := .sAddA) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtCopyR3) (next := .sqrtCopyBit1)
    (by decide) rfl { v1 with b1 := none } S2
  let S3 := update (update S2 .sTmp2 []) .sAddA (S .sR)
  have hS3 : update (update S2 .sTmp2 []) .sAddA
      ((S2 .sTmp2).reverse.map id ++ S2 .sAddA) = S3 := by
    simp [S3, S2, S1, hAddA]
  simp only [List.map_id, List.map_id'] at hS3 hr3
  rw [hS3] at hr3
  -- Copy sBit -> sAddB
  have hr4 := copy2B_run (src := .sBit) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .sqrtCopyBit1) (next := .sqrtCopyBit2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide)
    rfl { v1 with b1 := none } S3
  let S4 := update (update (update S3 .sBit []) .sTmp (b0 :: bt).reverse) .sTmp2 (b0 :: bt).reverse
  have hS4 : update (update (update S3 .sBit []) .sTmp ((S3 .sBit).reverse.map id ++ S3 .sTmp))
      .sTmp2 ((S3 .sBit).reverse.map id ++ S3 .sTmp2) = S4 := by
    simp [S4, S3, S2, S1, hBit]
  simp only [List.map_id, List.map_id'] at hS4 hr4
  rw [hS4] at hr4
  have hr5 := revB_run (src := .sTmp) (dst := .sBit) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtCopyBit2) (next := .sqrtCopyBit3)
    (by decide) rfl { v1 with b1 := none } S4
  let S5 := update (update S4 .sTmp []) .sBit (b0 :: bt)
  have hS5 : update (update S4 .sTmp []) .sBit ((S4 .sTmp).reverse.map id ++ S4 .sBit) = S5 := by
    simp [S5, S4]
  simp only [List.map_id, List.map_id'] at hS5 hr5
  rw [hS5] at hr5
  have hr6 := revB_run (src := .sTmp2) (dst := .sAddB) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtCopyBit3) (next := .sqrtCallAdd)
    (by decide) rfl { v1 with b1 := none } S5
  let S6 := update (update S5 .sTmp2 []) .sAddB (b0 :: bt)
  have hS6 : update (update S5 .sTmp2 []) .sAddB
      ((S5 .sTmp2).reverse.map id ++ S5 .sAddB) = S6 := by
    simp [S6, S5, S4, S3, S2, S1, hAddB]
  simp only [List.map_id, List.map_id'] at hS6 hr6
  rw [hS6] at hr6
  -- Call add
  let v6 : FState := { v1 with flag := false, b1 := none, rAdd := 1 }
  have hr7 : Run fProg 1 ⟨some .sqrtCallAdd, { v1 with b1 := none }, S6⟩
      ⟨some .addLoop, v6, S6⟩ := Run.single (by simp [fProg, v6])
  obtain ⟨tAdd, htAdd, v7, hr8, _, _, _, hrq7⟩ :=
    doAdd_run v6 S6 (by simp [S6, S5]) (by simp [S6, S5, S4, S3, S2, S1, hAddRes])
  let cand := addBits false (S .sR) (b0 :: bt)
  let S7 := update (update (update S6 .sAddA []) .sAddB []) .sAddRes cand
  have hS7 : update (update (update S6 .sAddA []) .sAddB []) .sAddRes
      (addBits v6.flag (S6 .sAddA) (S6 .sAddB)) = S7 := by
    simp [S7, S6, S5, S4, S3, v6, cand]
  rw [hS7] at hr8
  -- Copy sAddRes -> sCand, sMulA, sMulB
  have hr9 := copy2B_run (src := .sAddRes) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .sqrtAfterAdd1) (next := .sqrtAfterAdd2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v7 S7
  let S8 := update (update (update S7 .sAddRes []) .sTmp cand.reverse) .sTmp2 cand.reverse
  have hS8 : update (update (update S7 .sAddRes []) .sTmp
      ((S7 .sAddRes).reverse.map id ++ S7 .sTmp))
      .sTmp2 ((S7 .sAddRes).reverse.map id ++ S7 .sTmp2) = S8 := by
    simp [S8, S7, S6, S5]
  simp only [List.map_id, List.map_id'] at hS8 hr9
  rw [hS8] at hr9
  have hr10 := revB_run (src := .sTmp) (dst := .sCand) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtAfterAdd2) (next := .sqrtAfterAdd3)
    (by decide) rfl { v7 with b1 := none } S8
  let S9 := update (update S8 .sTmp []) .sCand cand
  have hS9 : update (update S8 .sTmp []) .sCand ((S8 .sTmp).reverse.map id ++ S8 .sCand) = S9 := by
    simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hCand]
  simp only [List.map_id, List.map_id'] at hS9 hr10
  rw [hS9] at hr10
  have hr11 := copy2B_run (src := .sTmp2) (d1 := .sMulA) (d2 := .sMulB)
    (self := .sqrtAfterAdd3) (next := .sqrtCallMul)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide)
    rfl { v7 with b1 := none } S9
  let S10 := update (update (update S9 .sTmp2 []) .sMulA cand) .sMulB cand
  have hS10 : update (update (update S9 .sTmp2 []) .sMulA
        ((S9 .sTmp2).reverse.map id ++ S9 .sMulA))
      .sMulB ((S9 .sTmp2).reverse.map id ++ S9 .sMulB) = S10 := by
    simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hMulA, hMulB]
  simp only [List.map_id, List.map_id'] at hS10 hr11
  rw [hS10] at hr11
  -- Call mul
  let v10 : FState := { v7 with b1 := none, rMul := 0 }
  have hr12 : Run fProg 1 ⟨some .sqrtCallMul, { v7 with b1 := none }, S10⟩
      ⟨some .mulLoop, v10, S10⟩ := Run.single (by simp [fProg, v10])
  obtain ⟨tMul, htMul, v11, hr13, _, _, hrq11⟩ :=
    doMul_run v10 S10
      (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hMulRes])
      (by simp [S10, S9, S8, S7])
      (by simp [S10, S9, S8, S7])
      (by simp [S10, S9, S8])
      (by simp [S10, S9])
      (by simp [S10])
  let sqC := mulBits cand cand
  let S11 := update (update (update S10 .sMulA []) .sMulB []) .sMulRes sqC
  have hS11 : update (update (update S10 .sMulA []) .sMulB []) .sMulRes
      (mulBits (S10 .sMulA) (S10 .sMulB)) = S11 := by
    simp [S11, S10, sqC]
  rw [hS11] at hr13
  -- Copy sX -> sSubA, move sMulRes -> sSubB
  have hr14 := copy2B_run (src := .sX) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .sqrtAfterMulCopyX1) (next := .sqrtAfterMulCopyX2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v11 S11
  let S12 := update (update (update S11 .sX []) .sTmp (S .sX).reverse) .sTmp2 (S .sX).reverse
  have hS12 : update (update (update S11 .sX []) .sTmp ((S11 .sX).reverse.map id ++ S11 .sTmp))
      .sTmp2 ((S11 .sX).reverse.map id ++ S11 .sTmp2) = S12 := by
    simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  simp only [List.map_id, List.map_id'] at hS12 hr14
  rw [hS12] at hr14
  have hr15 := revB_run (src := .sTmp) (dst := .sX) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtAfterMulCopyX2) (next := .sqrtAfterMulCopyX3)
    (by decide) rfl { v11 with b1 := none } S12
  let S13 := update (update S12 .sTmp []) .sX (S .sX)
  have hS13 : update (update S12 .sTmp []) .sX ((S12 .sTmp).reverse.map id ++ S12 .sX) = S13 := by
    simp [S13, S12]
  simp only [List.map_id, List.map_id'] at hS13 hr15
  rw [hS13] at hr15
  have hr16 := revB_run (src := .sTmp2) (dst := .sSubA) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtAfterMulCopyX3) (next := .sqrtAfterMulMoveSq1)
    (by decide) rfl { v11 with b1 := none } S13
  let S14 := update (update S13 .sTmp2 []) .sSubA (S .sX)
  have hS14 : update (update S13 .sTmp2 []) .sSubA
      ((S13 .sTmp2).reverse.map id ++ S13 .sSubA) = S14 := by
    simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hSubA]
  simp only [List.map_id, List.map_id'] at hS14 hr16
  rw [hS14] at hr16
  have hr17 := revB_run (src := .sMulRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtAfterMulMoveSq1) (next := .sqrtAfterMulMoveSq2)
    (by decide) rfl { v11 with b1 := none } S14
  let S15 := update (update S14 .sMulRes []) .sTmp sqC.reverse
  have hS15 : update (update S14 .sMulRes []) .sTmp
      ((S14 .sMulRes).reverse.map id ++ S14 .sTmp) = S15 := by
    simp [S15, S14, S13, S12, S11]
  simp only [List.map_id, List.map_id'] at hS15 hr17
  rw [hS15] at hr17
  have hr18 := revB_run (src := .sTmp) (dst := .sSubB) (hsrc := rfl) (hdst := rfl)
    (self := .sqrtAfterMulMoveSq2) (next := .sqrtCallSub)
    (by decide) rfl { v11 with b1 := none } S15
  let S16 := update (update S15 .sTmp []) .sSubB sqC
  have hS16 : update (update S15 .sTmp []) .sSubB
      ((S15 .sTmp).reverse.map id ++ S15 .sSubB) = S16 := by
    simp [S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hSubB]
  simp only [List.map_id, List.map_id'] at hS16 hr18
  rw [hS16] at hr18
  -- Call sub
  let v16 : FState := { v11 with flag := false, b1 := none, rSub := 0 }
  have hr19 : Run fProg 1 ⟨some .sqrtCallSub, { v11 with b1 := none }, S16⟩
      ⟨some .subLoop, v16, S16⟩ := Run.single (by simp [fProg, v16])
  obtain ⟨tSub, htSub, v17, hr20, hf17, _, _, _, hrq17⟩ :=
    doSub_run v16 S16 rfl (by simp [S16])
      (by simp [S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hSubRes])
  let S17 := update (update (update S16 .sSubA []) .sSubB []) .sSubRes (subBits (S .sX) sqC).2
  have hS17 : update (update (update S16 .sSubA []) .sSubB []) .sSubRes
      (subBits (S16 .sSubA) (S16 .sSubB)).2 = S17 := by
    simp [S17, S16, S15, S14]
  rw [hS17] at hr20
  have hS16A : S16 .sSubA = S .sX := by simp [S16, S15, S14]
  have hS16B : S16 .sSubB = sqC := by simp [S16]
  rw [hS16A, hS16B] at hf17 htSub
  -- Clear sSubRes
  have hr21 := clearB_run (k := .sSubRes) (hk := rfl) (self := .sqrtAfterSubClear)
    (next := .sqrtAfterSubBranch) rfl v17 S17
  let S18 := update S17 .sSubRes []
  -- Branch on flag
  have hcand_len : cand.length ≤ max (S .sR).length (bt.length + 1) + 1 := by
    have h : cand.length ≤ max (S .sR).length (b0 :: bt).length + 1 :=
      addBits_length_le false (S .sR) (b0 :: bt)
    simp only [List.length_cons] at h
    omega
  have hsq_len : sqC.length ≤ 3 * cand.length := by
    have h : sqC.length ≤ _ := mulBits_length_le cand cand
    omega
  have hsub_len : (subBits (S .sX) sqC).2.length = max (S .sX).length sqC.length :=
    subBits_length (S .sX) sqC
  have hr_pre := ((((((((((((((((((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans
    hr5).trans hr6).trans hr7).trans hr8).trans hr9).trans hr10).trans hr11).trans hr12).trans
    hr13).trans hr14).trans hr15).trans hr16).trans hr17).trans hr18).trans hr19).trans
    hr20).trans hr21
  have hS18_base : ∀ j, j ≠ .sCand → S18 j = S j := by
    intro j hj
    by_cases h1 : j = .sSubRes
    · subst h1; simp [S18, hSubRes]
    · by_cases h2 : j = .sSubB
      · subst h2; simp [S18, S17, hSubB]
      · by_cases h3 : j = .sSubA
        · subst h3; simp [S18, S17, hSubA]
        · by_cases h4 : j = .sTmp
          · subst h4; simp [S18, S17, S16, hTmp]
          · by_cases h5 : j = .sMulRes
            · subst h5; simp [S18, S17, S16, S15, hMulRes]
            · by_cases h6 : j = .sTmp2
              · subst h6; simp [S18, S17, S16, S15, S14, hTmp2]
              · by_cases h7 : j = .sX
                · subst h7; simp [S18, S17, S16, S15, S14, S13]
                · by_cases h8 : j = .sMulB
                  · subst h8; simp [S18, S17, S16, S15, S14, S13, S12, S11, hMulB]
                  · by_cases h9 : j = .sMulA
                    · subst h9; simp [S18, S17, S16, S15, S14, S13, S12, S11, hMulA]
                    · by_cases h10 : j = .sAddRes
                      · subst h10
                        simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, hAddRes]
                      · by_cases h11 : j = .sAddB
                        · subst h11
                          simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, hAddB]
                        · by_cases h12 : j = .sAddA
                          · subst h12
                            simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, hAddA]
                          · by_cases h13 : j = .sBit
                            · subst h13
                              simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7,
                                S6, S5, hBit]
                            · by_cases h14 : j = .sR
                              · subst h14
                                simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7,
                                  S6, S5, S4, S3, S2]
                              · simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7,
                                  S6, S5, S4, S3, S2, S1,
                                  hj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  have hS18_cand : S18 .sCand = cand := by
    simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9]
  have hS18_eq : S18 = update S .sCand cand := by
    funext j
    by_cases hj : j = .sCand
    · subst hj; simp [hS18_cand]
    · simp [hS18_base j hj, hj]
  change Run fProg _ _ ⟨_, _, S18⟩ at hr_pre
  rw [hS18_eq] at hr_pre
  refine ⟨_, ?_, { v17 with b1 := none }, hr_pre, hf17,
    by simp [hrq17, hrq11, hrq7, v16, v10, v6, v1]⟩
  simp only [S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S17,
    update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    List.length_reverse, hBit, List.length_cons, hsub_len] at htAdd htMul htSub ⊢
  have hrle : (S .sR).length ≤ max (S .sR).length (bt.length + 1) := le_max_left _ _
  have hble : bt.length + 1 ≤ max (S .sR).length (bt.length + 1) := le_max_right _ _
  have hm2 : max (S .sX).length sqC.length ≤ (S .sX).length + sqC.length :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  nlinarith

private lemma doSqrtLoop_run (v : FState) (S : ∀ j, List (FΓ j))
    (k : ℕ) (hBit : S .sBit = List.replicate k false ++ [true])
    (hCand : S .sCand = []) (hMulA : S .sMulA = []) (hMulB : S .sMulB = [])
    (hMulRes : S .sMulRes = []) (hAddA : S .sAddA = []) (hAddB : S .sAddB = [])
    (hAddRes : S .sAddRes = []) (hSubA : S .sSubA = []) (hSubB : S .sSubB = [])
    (hSubRes : S .sSubRes = []) (hTmp : S .sTmp = []) (hTmp2 : S .sTmp2 = []) :
    ∃ t ≤ (k + 1) *
        (100 * ((S .sX).length + max (S .sR).length (k + 2) + k + 2) ^ 2 + 100) +
        (S .sX).length + 3,
      ∃ v',
        Run fProg t ⟨some .sqrtLoop, v, S⟩
          ⟨some (retSqrtLab v.rSqrt), v',
            update (update (update S .sX []) .sBit []) .sR
              (isqrtLoop (S .sX) (S .sR) (List.replicate k false ++ [true]))⟩ ∧
        v'.rSqrt = v.rSqrt := by
  induction k generalizing v S with
  | zero =>
    obtain ⟨tPre, htPre, v18, hr_pre, hf18, hrq18⟩ :=
      doSqrtStep_run v S true [] (by simpa using hBit)
        hCand hMulA hMulB hMulRes hAddA hAddB hAddRes hSubA hSubB hSubRes hTmp hTmp2
    let cand := addBits false (S .sR) [true]
    let sqC := mulBits cand cand
    have hcand_len : cand.length ≤ max (S .sR).length 1 + 1 := by
      have h : cand.length ≤ max (S .sR).length ([true] : List Bool).length + 1 :=
        addBits_length_le false (S .sR) [true]
      simpa using h
    cases hbw : (subBits (S .sX) sqC).1 with
    | true =>
      have hr22 : Run fProg 1 ⟨some .sqrtAfterSubBranch, v18, update S .sCand cand⟩
          ⟨some .sqrtClearCand, v18, update S .sCand cand⟩ :=
        Run.single (by simp [fProg, hf18, hbw, cand, sqC])
      have hr23 := clearB_run (k := .sCand) (hk := rfl) (self := .sqrtClearCand)
        (next := .sqrtPopBit) rfl v18 (update S .sCand cand)
      have hclr : update (update S .sCand cand) .sCand [] = S := by
        funext j; by_cases hj : j = .sCand
        · subst hj; simp [hCand]
        · simp [hj]
      rw [hclr] at hr23
      have hr24 : Run fProg 1 ⟨some .sqrtPopBit, { v18 with b1 := none }, S⟩
          ⟨some .sqrtLoop, { v18 with b1 := none }, update S .sBit []⟩ :=
        Run.single (by simp [fProg, hBit])
      have hr25 : Run fProg 1 ⟨some .sqrtLoop, { v18 with b1 := none }, update S .sBit []⟩
          ⟨some .sqrtCleanX, { v18 with b1 := none }, update S .sBit []⟩ :=
        Run.single (by simp [fProg])
      have hr26 := clearB_run (k := .sX) (hk := rfl) (self := .sqrtCleanX) (next := .sqrtDone)
        rfl { v18 with b1 := none } (update S .sBit [])
      have hr27 : Run fProg 1 ⟨some .sqrtDone, { v18 with b1 := none },
          update (update S .sBit []) .sX []⟩
          ⟨some (retSqrtLab v.rSqrt), { v18 with b1 := none },
            update (update S .sBit []) .sX []⟩ :=
        Run.single (by simp [fProg, hrq18])
      have hfin : update (update S .sBit []) .sX [] =
          update (update (update S .sX []) .sBit []) .sR
            (isqrtLoop (S .sX) (S .sR) (List.replicate 0 false ++ [true])) := by
        funext j
        by_cases hjr : j = .sR
        · subst hjr; simp [isqrtLoop, cand, sqC, hbw]
        · by_cases hjb : j = .sBit
          · subst hjb; simp
          · by_cases hjx : j = .sX
            · subst hjx; simp
            · simp [hjr, hjb, hjx]
      have hrun := (((((hr_pre.trans hr22).trans hr23).trans hr24).trans hr25).trans hr26).trans
        hr27
      rw [hfin] at hrun
      refine ⟨_, ?_, { v18 with b1 := none }, hrun, hrq18⟩
      simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.length_nil, zero_add, add_zero, one_mul] at htPre ⊢
      have hsq : ((S .sX).length + max (S .sR).length 1 + 2) ^ 2 ≤
          ((S .sX).length + max (S .sR).length 2 + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h1 : max (S .sR).length 1 ≤ max (S .sR).length 2 := by omega
      nlinarith
    | false =>
      have hr22 : Run fProg 1 ⟨some .sqrtAfterSubBranch, v18, update S .sCand cand⟩
          ⟨some .sqrtClearR, v18, update S .sCand cand⟩ :=
        Run.single (by simp [fProg, hf18, hbw, cand, sqC])
      have hr23 := clearB_run (k := .sR) (hk := rfl) (self := .sqrtClearR)
        (next := .sqrtMoveCand1) rfl v18 (update S .sCand cand)
      let S19 := update (update S .sCand cand) .sR []
      have hr24 := revB_run (src := .sCand) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
        (self := .sqrtMoveCand1) (next := .sqrtMoveCand2)
        (by decide) rfl { v18 with b1 := none } S19
      let S20 := update (update S19 .sCand []) .sTmp cand.reverse
      have hS20 : update (update S19 .sCand []) .sTmp
          ((S19 .sCand).reverse.map id ++ S19 .sTmp) = S20 := by
        simp [S20, S19, hTmp]
      simp only [List.map_id, List.map_id'] at hS20 hr24
      rw [hS20] at hr24
      have hr25 := revB_run (src := .sTmp) (dst := .sR) (hsrc := rfl) (hdst := rfl)
        (self := .sqrtMoveCand2) (next := .sqrtPopBit)
        (by decide) rfl { v18 with b1 := none } S20
      let S21 := update S .sR cand
      have hS21 : update (update S20 .sTmp []) .sR
          ((S20 .sTmp).reverse.map id ++ S20 .sR) = S21 := by
        funext j
        by_cases hjr : j = .sR
        · subst hjr; simp [S21, S20, S19]
        · by_cases hjt : j = .sTmp
          · subst hjt; simp [S21, S20, hTmp]
          · by_cases hjc : j = .sCand
            · subst hjc; simp [S21, S20, hCand]
            · simp [S21, S20, S19, hjr, hjt, hjc]
      simp only [List.map_id, List.map_id'] at hS21 hr25
      rw [hS21] at hr25
      have hr26 : Run fProg 1 ⟨some .sqrtPopBit, { v18 with b1 := none }, S21⟩
          ⟨some .sqrtLoop, { v18 with b1 := none }, update S21 .sBit []⟩ :=
        Run.single (by simp [fProg, S21, hBit])
      have hr27 : Run fProg 1 ⟨some .sqrtLoop, { v18 with b1 := none }, update S21 .sBit []⟩
          ⟨some .sqrtCleanX, { v18 with b1 := none }, update S21 .sBit []⟩ :=
        Run.single (by simp [fProg])
      have hr28 := clearB_run (k := .sX) (hk := rfl) (self := .sqrtCleanX) (next := .sqrtDone)
        rfl { v18 with b1 := none } (update S21 .sBit [])
      have hr29 : Run fProg 1 ⟨some .sqrtDone, { v18 with b1 := none },
          update (update S21 .sBit []) .sX []⟩
          ⟨some (retSqrtLab v.rSqrt), { v18 with b1 := none },
            update (update S21 .sBit []) .sX []⟩ :=
        Run.single (by simp [fProg, hrq18])
      have hfin : update (update S21 .sBit []) .sX [] =
          update (update (update S .sX []) .sBit []) .sR
            (isqrtLoop (S .sX) (S .sR) (List.replicate 0 false ++ [true])) := by
        funext j
        by_cases hjr : j = .sR
        · subst hjr; simp [S21, isqrtLoop, cand, sqC, hbw]
        · by_cases hjb : j = .sBit
          · subst hjb; simp [S21]
          · by_cases hjx : j = .sX
            · subst hjx; simp [S21]
            · simp [S21, hjr, hjb, hjx]
      have hrun := (((((((hr_pre.trans hr22).trans hr23).trans hr24).trans hr25).trans hr26).trans
        hr27).trans hr28).trans hr29
      rw [hfin] at hrun
      refine ⟨_, ?_, { v18 with b1 := none }, hrun, hrq18⟩
      simp only [S19, S20, S21, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.length_reverse, List.length_nil, zero_add, add_zero, one_mul] at htPre ⊢
      have hsq : ((S .sX).length + max (S .sR).length 1 + 2) ^ 2 ≤
          ((S .sX).length + max (S .sR).length 2 + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hrle : (S .sR).length ≤ max (S .sR).length 2 := le_max_left _ _
      have h1 : max (S .sR).length 1 ≤ max (S .sR).length 2 := by omega
      nlinarith
  | succ k ih =>
    let bitTail := List.replicate k false ++ [true]
    let bit := false :: bitTail
    have hBit' : S .sBit = bit := hBit
    obtain ⟨tPre, htPre, v18, hr_pre, hf18, hrq18⟩ :=
      doSqrtStep_run v S false bitTail hBit'
        hCand hMulA hMulB hMulRes hAddA hAddB hAddRes hSubA hSubB hSubRes hTmp hTmp2
    let cand := addBits false (S .sR) bit
    let sqC := mulBits cand cand
    have hbt_len : bitTail.length = k + 1 := by simp [bitTail]
    have hcand_len : cand.length ≤ max (S .sR).length (k + 2) + 1 := by
      have h : cand.length ≤ max (S .sR).length bit.length + 1 :=
        addBits_length_le false (S .sR) bit
      simp only [bit, List.length_cons, hbt_len] at h
      omega
    have hne_bt : bitTail.isEmpty = false := by cases k <;> simp [bitTail]
    cases hbw : (subBits (S .sX) sqC).1 with
    | true =>
      have hr22 : Run fProg 1 ⟨some .sqrtAfterSubBranch, v18, update S .sCand cand⟩
          ⟨some .sqrtClearCand, v18, update S .sCand cand⟩ :=
        Run.single (by simp [fProg, hf18, hbw, cand, sqC, bit])
      have hr23 := clearB_run (k := .sCand) (hk := rfl) (self := .sqrtClearCand)
        (next := .sqrtPopBit) rfl v18 (update S .sCand cand)
      have hclr : update (update S .sCand cand) .sCand [] = S := by
        funext j; by_cases hj : j = .sCand
        · subst hj; simp [hCand]
        · simp [hj]
      rw [hclr] at hr23
      let Snext := update S .sBit bitTail
      have hr24 : Run fProg 1 ⟨some .sqrtPopBit, { v18 with b1 := none }, S⟩
          ⟨some .sqrtLoop, { v18 with b1 := none }, Snext⟩ :=
        Run.single (by simp [fProg, hBit', bit, Snext])
      obtain ⟨tRec, htRec, v', hrRec, hrq'⟩ :=
        ih { v18 with b1 := none } Snext (by simp [Snext, bitTail])
          (by simp [Snext, hCand]) (by simp [Snext, hMulA]) (by simp [Snext, hMulB])
          (by simp [Snext, hMulRes]) (by simp [Snext, hAddA]) (by simp [Snext, hAddB])
          (by simp [Snext, hAddRes]) (by simp [Snext, hSubA]) (by simp [Snext, hSubB])
          (by simp [Snext, hSubRes]) (by simp [Snext, hTmp]) (by simp [Snext, hTmp2])
      have hfin : update (update (update Snext .sX []) .sBit []) .sR
          (isqrtLoop (Snext .sX) (Snext .sR) (List.replicate k false ++ [true])) =
          update (update (update S .sX []) .sBit []) .sR
            (isqrtLoop (S .sX) (S .sR) (List.replicate (k + 1) false ++ [true])) := by
        funext j
        by_cases hjr : j = .sR
        · subst hjr
          simp only [Snext, update_self, update_of_ne (by decide : FK.sX ≠ .sBit),
            update_of_ne (by decide : FK.sR ≠ .sBit), List.replicate_succ, List.cons_append,
            isqrtLoop, bitTail, hne_bt, Bool.false_eq_true, ↓reduceIte]
          simp [cand, sqC, bit, bitTail, hbw]
        · by_cases hjb : j = .sBit
          · subst hjb; simp [Snext]
          · by_cases hjx : j = .sX
            · subst hjx; simp [Snext]
            · simp [Snext, hjr, hjb, hjx]
      rw [hfin] at hrRec
      have hrun := (((hr_pre.trans hr22).trans hr23).trans hr24).trans hrRec
      dsimp only at hrun
      rw [hrq18] at hrun
      refine ⟨_, ?_, v', hrun, by simpa [hrq18] using hrq'⟩
      simp only [Snext, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        hbt_len] at htPre htRec ⊢
      have hsq1 : ((S .sX).length + max (S .sR).length (k + 1 + 1) + 2) ^ 2 ≤
          ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hsq2 : ((S .sX).length + max (S .sR).length (k + 2) + k + 2) ^ 2 ≤
          ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hrec_le : tRec ≤ (k + 1) *
          (100 * ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 + 100) +
          (S .sX).length + 3 :=
        le_trans htRec (by gcongr)
      have hstep_le : tPre + 1 + (cand.length + 1) + 1 ≤
          100 * ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 + 100 := by
        have hm1 : max (S .sR).length (k + 2) ≤ max (S .sR).length (k + 1 + 2) := by omega
        nlinarith
      nlinarith
    | false =>
      have hr22 : Run fProg 1 ⟨some .sqrtAfterSubBranch, v18, update S .sCand cand⟩
          ⟨some .sqrtClearR, v18, update S .sCand cand⟩ :=
        Run.single (by simp [fProg, hf18, hbw, cand, sqC, bit])
      have hr23 := clearB_run (k := .sR) (hk := rfl) (self := .sqrtClearR)
        (next := .sqrtMoveCand1) rfl v18 (update S .sCand cand)
      let S19 := update (update S .sCand cand) .sR []
      have hr24 := revB_run (src := .sCand) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
        (self := .sqrtMoveCand1) (next := .sqrtMoveCand2)
        (by decide) rfl { v18 with b1 := none } S19
      let S20 := update (update S19 .sCand []) .sTmp cand.reverse
      have hS20 : update (update S19 .sCand []) .sTmp
          ((S19 .sCand).reverse.map id ++ S19 .sTmp) = S20 := by
        simp [S20, S19, hTmp]
      simp only [List.map_id, List.map_id'] at hS20 hr24
      rw [hS20] at hr24
      have hr25 := revB_run (src := .sTmp) (dst := .sR) (hsrc := rfl) (hdst := rfl)
        (self := .sqrtMoveCand2) (next := .sqrtPopBit)
        (by decide) rfl { v18 with b1 := none } S20
      let S21 := update S .sR cand
      have hS21 : update (update S20 .sTmp []) .sR
          ((S20 .sTmp).reverse.map id ++ S20 .sR) = S21 := by
        funext j
        by_cases hjr : j = .sR
        · subst hjr; simp [S21, S20, S19]
        · by_cases hjt : j = .sTmp
          · subst hjt; simp [S21, S20, hTmp]
          · by_cases hjc : j = .sCand
            · subst hjc; simp [S21, S20, hCand]
            · simp [S21, S20, S19, hjr, hjt, hjc]
      simp only [List.map_id, List.map_id'] at hS21 hr25
      rw [hS21] at hr25
      let Snext := update S21 .sBit bitTail
      have hr26 : Run fProg 1 ⟨some .sqrtPopBit, { v18 with b1 := none }, S21⟩
          ⟨some .sqrtLoop, { v18 with b1 := none }, Snext⟩ :=
        Run.single (by simp [fProg, S21, hBit', bit, Snext])
      obtain ⟨tRec, htRec, v', hrRec, hrq'⟩ :=
        ih { v18 with b1 := none } Snext (by simp [Snext, bitTail])
          (by simp [Snext, S21, hCand]) (by simp [Snext, S21, hMulA]) (by simp [Snext, S21, hMulB])
          (by simp [Snext, S21, hMulRes]) (by simp [Snext, S21, hAddA])
          (by simp [Snext, S21, hAddB])
          (by simp [Snext, S21, hAddRes]) (by simp [Snext, S21, hSubA])
          (by simp [Snext, S21, hSubB])
          (by simp [Snext, S21, hSubRes]) (by simp [Snext, S21, hTmp]) (by simp [Snext, S21, hTmp2])
      have hfin : update (update (update Snext .sX []) .sBit []) .sR
          (isqrtLoop (Snext .sX) (Snext .sR) (List.replicate k false ++ [true])) =
          update (update (update S .sX []) .sBit []) .sR
            (isqrtLoop (S .sX) (S .sR) (List.replicate (k + 1) false ++ [true])) := by
        funext j
        by_cases hjr : j = .sR
        · subst hjr
          simp only [Snext, S21, update_self, update_of_ne (by decide : FK.sX ≠ .sBit),
            update_of_ne (by decide : FK.sX ≠ .sR),
            update_of_ne (by decide : FK.sR ≠ .sBit), List.replicate_succ, List.cons_append,
            isqrtLoop, bitTail, hne_bt, Bool.false_eq_true, ↓reduceIte]
          simp [cand, sqC, bit, bitTail, hbw]
        · by_cases hjb : j = .sBit
          · subst hjb; simp [Snext, S21]
          · by_cases hjx : j = .sX
            · subst hjx; simp [Snext, S21]
            · simp [Snext, S21, hjr, hjb, hjx]
      rw [hfin] at hrRec
      have hrun := (((((hr_pre.trans hr22).trans hr23).trans hr24).trans hr25).trans hr26).trans
        hrRec
      dsimp only at hrun
      rw [hrq18] at hrun
      refine ⟨_, ?_, v', hrun, by simpa [hrq18] using hrq'⟩
      simp only [S19, S20, S21, Snext, update_self, update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, List.length_reverse, hbt_len] at htPre htRec ⊢
      have hsq1 : ((S .sX).length + max (S .sR).length (k + 1 + 1) + 2) ^ 2 ≤
          ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hsq2 : ((S .sX).length + max cand.length (k + 2) + k + 2) ^ 2 ≤
          ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hrec_le : tRec ≤ (k + 1) *
          (100 * ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 + 100) +
          (S .sX).length + 3 :=
        le_trans htRec (by gcongr)
      have hstep_le : tPre + 1 + ((S .sR).length + 1) + (cand.length + 1) + (cand.length + 1) + 1 ≤
          100 * ((S .sX).length + max (S .sR).length (k + 1 + 2) + (k + 1) + 2) ^ 2 + 100 := by
        have hm1 : max (S .sR).length (k + 2) ≤ max (S .sR).length (k + 1 + 2) := by omega
        have hrle : (S .sR).length ≤ max (S .sR).length (k + 1 + 2) := le_max_left _ _
        nlinarith
      nlinarith

private lemma doSqrt_run (v : FState) (S : ∀ j, List (FΓ j))
    (hR : S .sR = []) (hBit : S .sBit = []) (hCand : S .sCand = [])
    (hMulA : S .sMulA = []) (hMulB : S .sMulB = []) (hMulRes : S .sMulRes = [])
    (hAddA : S .sAddA = []) (hAddB : S .sAddB = []) (hAddRes : S .sAddRes = [])
    (hSubA : S .sSubA = []) (hSubB : S .sSubB = []) (hSubRes : S .sSubRes = [])
    (hTmp : S .sTmp = []) (hTmp2 : S .sTmp2 = []) :
    ∃ t ≤ ((S .sX).length + 1) * (100 * (3 * (S .sX).length + 2) ^ 2 + 110) + 10,
      ∃ v',
        Run fProg t ⟨some .sqrtInit, v, S⟩
          ⟨some (retSqrtLab v.rSqrt), v',
            update (update S .sX []) .sR (isqrtBits (S .sX))⟩ ∧
        v'.rSqrt = v.rSqrt := by
  cases hx : S .sX with
  | nil =>
    have hr1 : Run fProg 1 ⟨some .sqrtInit, v, S⟩ ⟨some .sqrtDone, { v with b1 := none }, S⟩ :=
      Run.single (by simp [fProg, hx])
    have hr2 : Run fProg 1 ⟨some .sqrtDone, { v with b1 := none }, S⟩
        ⟨some (retSqrtLab v.rSqrt), { v with b1 := none }, S⟩ :=
      Run.single (by simp [fProg])
    have hSeq : S = update (update S .sX []) .sR (isqrtBits []) := by
      funext j
      by_cases hjr : j = .sR
      · subst hjr; simp [hR, isqrtBits]
      · by_cases hjx : j = .sX
        · subst hjx; simp [hx]
        · simp [hjr, hjx]
    rw [← hSeq]
    exact ⟨2, by simp, { v with b1 := none }, hr1.trans hr2, rfl⟩
  | cons b tl =>
    let v1 : FState := { v with b1 := some b }
    have hr0 : Run fProg 1 ⟨some .sqrtInit, v, S⟩ ⟨some .sqrtCopyX1, v1, S⟩ :=
      Run.single (by simp [fProg, hx, v1])
    have hr1 := copy2B_run (src := .sX) (d1 := .sTmp) (d2 := .sTmp2)
      (self := .sqrtCopyX1) (next := .sqrtCopyX2)
      (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v1 S
    let S1 := update (update (update S .sX []) .sTmp (b :: tl).reverse) .sTmp2 (b :: tl).reverse
    have hS1 : update (update (update S .sX []) .sTmp ((S .sX).reverse.map id ++ S .sTmp))
        .sTmp2 ((S .sX).reverse.map id ++ S .sTmp2) = S1 := by simp [S1, hx, hTmp, hTmp2]
    simp only [List.map_id, List.map_id'] at hS1 hr1
    rw [hS1] at hr1
    have hr2 := revB_run (src := .sTmp) (dst := .sX) (hsrc := rfl) (hdst := rfl)
      (self := .sqrtCopyX2) (next := .sqrtPopOne)
      (by decide) rfl { v1 with b1 := none } S1
    let S2 := update (update S1 .sTmp []) .sX (b :: tl)
    have hS2 : update (update S1 .sTmp []) .sX ((S1 .sTmp).reverse.map id ++ S1 .sX) = S2 := by
      simp [S2, S1]
    simp only [List.map_id, List.map_id'] at hS2 hr2
    rw [hS2] at hr2
    let S3 := update (update S2 .sTmp2 (b :: tl).reverse.tail) .sBit [true]
    have hr3 : Run fProg 1 ⟨some .sqrtPopOne, { v1 with b1 := none }, S2⟩
        ⟨some .sqrtBuildBit, { v1 with b1 := none }, S3⟩ :=
      Run.single (by simp [fProg, S3, S2, S1, hBit])
    have hr4 := sqrtBuildBit_run { v1 with b1 := none } S3
    have htl_len : (S3 .sTmp2).length = tl.length := by
      simp [S3]
    let S4 := update S .sBit (List.replicate tl.length false ++ [true])
    have hS4 : update (update S3 .sTmp2 []) .sBit
        (List.replicate (S3 .sTmp2).length false ++ S3 .sBit) = S4 := by
      funext j
      by_cases hjb : j = .sBit
      · subst hjb; simp [S4, S3]
      · by_cases hjt2 : j = .sTmp2
        · subst hjt2; simp [S4, S3, hTmp2]
        · by_cases hjx : j = .sX
          · subst hjx; simp [S4, S3, S2, hx]
          · by_cases hjt : j = .sTmp
            · subst hjt; simp [S4, S3, S2, hTmp]
            · simp [S4, S3, S2, S1, hjb, hjt2, hjx, hjt]
    rw [hS4] at hr4
    obtain ⟨tLoop, htLoop, v', hr5, hrq'⟩ :=
      doSqrtLoop_run { v1 with b1 := none } S4 tl.length (by simp [S4])
        (by simp [S4, hCand]) (by simp [S4, hMulA]) (by simp [S4, hMulB])
        (by simp [S4, hMulRes]) (by simp [S4, hAddA]) (by simp [S4, hAddB])
        (by simp [S4, hAddRes]) (by simp [S4, hSubA]) (by simp [S4, hSubB])
        (by simp [S4, hSubRes]) (by simp [S4, hTmp]) (by simp [S4, hTmp2])
    have hfin : update (update (update S4 .sX []) .sBit []) .sR
        (isqrtLoop (S4 .sX) (S4 .sR) (List.replicate tl.length false ++ [true])) =
        update (update S .sX []) .sR (isqrtBits (b :: tl)) := by
      funext j
      by_cases hjr : j = .sR
      · subst hjr; simp [S4, hx, hR, isqrtBits]
      · by_cases hjb : j = .sBit
        · subst hjb; simp [S4, hBit]
        · by_cases hjx : j = .sX
          · subst hjx; simp [S4]
          · simp [S4, hjr, hjb, hjx]
    rw [hfin] at hr5
    refine ⟨_, ?_, v', ((((hr0.trans hr1).trans hr2).trans hr3).trans hr4).trans hr5, hrq'⟩
    have hS1t : (S1 .sTmp).length = tl.length + 1 := by simp [S1]
    have hS4x : (S4 .sX).length = tl.length + 1 := by simp [S4, hx]
    have hS4r : (S4 .sR).length = 0 := by simp [S4, hR]
    rw [hS4x, hS4r] at htLoop
    rw [hx, hS1t, htl_len]
    simp only [List.length_cons, Nat.zero_max] at htLoop ⊢
    nlinarith

/-! ### Part 5: End-to-end `fermatFactor` TM2 run and polynomial time bound -/

@[simp]
private def emptyStk : ∀ j : FK, List (FΓ j) := fun _ => []

@[reducible]
private def fermatTM2 : FinTM2 where
  K := FK
  k₀ := .inp
  k₁ := .out
  Γ := FΓ
  Λ := FLab
  main := .main
  σ := FState
  initialState := initFState
  m := fProg

private lemma fermatPhase01_run (M : ℕ) :
    ∃ (ABits : List Bool) (v15 : FState) (t01 : ℕ),
      val ABits = (if M.sqrt * M.sqrt = M then M.sqrt else M.sqrt + 1) ∧
      ABits.length ≤ 2 * (encodeNat M).length + 1 ∧
      t01 ≤ 40000 * ((encodeNat M).length + 1) ^ 3 + 1000 ∧
      Run fProg t01 (initList fermatTM2 (encodeNat M))
        ⟨some .phase2Prep, v15,
          update (update emptyStk .sM (encodeNat M)) .sA ABits⟩ := by
  set m := encodeNat M
  set L := m.length
  set S0 : ∀ j, List (FΓ j) := (initList fermatTM2 m).stk
  have hS0_inp : S0 .inp = m := rfl
  have hS0_ne : ∀ j, j ≠ .inp → S0 j = [] := fun j hj => by simp [S0, initList, fermatTM2, hj]
  -- Phase 0: initCopy1..3 -> sqrtInit
  have hr0 : Run fProg 1 (initList fermatTM2 m) ⟨some .initCopy1, initFState, S0⟩ :=
    Run.single (by simp [fProg, initList, fermatTM2, S0])
  have hr1 := copy2B_run (src := .inp) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .initCopy1) (next := .initCopy2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl initFState S0
  let S1 := update (update (update S0 .inp []) .sTmp m.reverse) .sTmp2 m.reverse
  have hS1 : update (update (update S0 .inp []) .sTmp ((S0 .inp).reverse.map id ++ S0 .sTmp))
      .sTmp2 ((S0 .inp).reverse.map id ++ S0 .sTmp2) = S1 := by
    simp [S1, hS0_inp, hS0_ne .sTmp (by decide), hS0_ne .sTmp2 (by decide)]
  simp only [List.map_id, List.map_id'] at hS1 hr1
  rw [hS1] at hr1
  have hr2 := revB_run (src := .sTmp) (dst := .sM) (hsrc := rfl) (hdst := rfl)
    (self := .initCopy2) (next := .initCopy3)
    (by decide) rfl { initFState with b1 := none } S1
  let S2 := update (update S1 .sTmp []) .sM m
  have hS2 : update (update S1 .sTmp []) .sM ((S1 .sTmp).reverse.map id ++ S1 .sM) = S2 := by
    simp [S2, S1, hS0_ne .sM (by decide)]
  simp only [List.map_id, List.map_id'] at hS2 hr2
  rw [hS2] at hr2
  have hr3 := revB_run (src := .sTmp2) (dst := .sX) (hsrc := rfl) (hdst := rfl)
    (self := .initCopy3) (next := .sqrtInit)
    (by decide) rfl { initFState with b1 := none } S2
  let S3 := update (update emptyStk .sM m) .sX m
  have hS3 : update (update S2 .sTmp2 []) .sX ((S2 .sTmp2).reverse.map id ++ S2 .sX) = S3 := by
    funext j
    by_cases hjx : j = .sX
    · subst hjx; simp [S3, S2, S1, hS0_ne .sX (by decide)]
    · by_cases hjm : j = .sM
      · subst hjm; simp [S3, S2]
      · by_cases hji : j = .inp
        · subst hji; simp [S3, S2, S1]
        · by_cases hjt : j = .sTmp
          · subst hjt; simp [S3, S2]
          · by_cases hjt2 : j = .sTmp2
            · subst hjt2; simp [S3]
            · simp [S3, S2, S1, emptyStk, hjx, hjm, hji, hjt, hjt2, hS0_ne j hji]
  simp only [List.map_id, List.map_id'] at hS3 hr3
  rw [hS3] at hr3
  -- Phase 1: sqrt(M)
  obtain ⟨tSq1, htSq1, v4, hr4, hrq4⟩ :=
    doSqrt_run { initFState with b1 := none } S3
      (by simp [S3]) (by simp [S3]) (by simp [S3]) (by simp [S3]) (by simp [S3]) (by simp [S3])
      (by simp [S3]) (by simp [S3]) (by simp [S3]) (by simp [S3]) (by simp [S3]) (by simp [S3])
      (by simp [S3]) (by simp [S3])
  set sBits := isqrtBits m
  have hs_val : val sBits = Nat.sqrt M := by
    rw [(isqrtBits_spec m).1, val_encodeNat]
  have hs_len : sBits.length ≤ 2 * L := (isqrtBits_spec m).2
  let S4 := update (update emptyStk .sM m) .sR sBits
  have hS4 : update (update S3 .sX []) .sR (isqrtBits (S3 .sX)) = S4 := by
    funext j
    by_cases hjr : j = .sR
    · subst hjr; simp [S4, S3, sBits]
    · by_cases hjx : j = .sX
      · subst hjx; simp [S4, S3]
      · by_cases hjm : j = .sM
        · subst hjm; simp [S4, S3]
        · simp [S4, S3, hjr, hjx, hjm]
  rw [hS4] at hr4
  -- Copy sR -> sA, sMulA, sMulB
  have hr5 := copy2B_run (src := .sR) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .phase1Copy1) (next := .phase1Copy2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v4 S4
  let S5 := update (update (update S4 .sR []) .sTmp sBits.reverse) .sTmp2 sBits.reverse
  have hS5 : update (update (update S4 .sR []) .sTmp ((S4 .sR).reverse.map id ++ S4 .sTmp))
      .sTmp2 ((S4 .sR).reverse.map id ++ S4 .sTmp2) = S5 := by simp [S5, S4]
  simp only [List.map_id, List.map_id'] at hS5 hr5
  rw [hS5] at hr5
  have hr6 := revB_run (src := .sTmp) (dst := .sA) (hsrc := rfl) (hdst := rfl)
    (self := .phase1Copy2) (next := .phase1Copy3)
    (by decide) rfl { v4 with b1 := none } S5
  let S6 := update (update S5 .sTmp []) .sA sBits
  have hS6 : update (update S5 .sTmp []) .sA ((S5 .sTmp).reverse.map id ++ S5 .sA) = S6 := by
    simp [S6, S5, S4]
  simp only [List.map_id, List.map_id'] at hS6 hr6
  rw [hS6] at hr6
  have hr7 := copy2B_run (src := .sTmp2) (d1 := .sMulA) (d2 := .sMulB)
    (self := .phase1Copy3) (next := .phase1CallMul)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide)
    rfl { v4 with b1 := none } S6
  let S7 := update (update (update (update emptyStk .sM m) .sA sBits) .sMulA sBits)
    .sMulB sBits
  have hS7 : update (update (update S6 .sTmp2 []) .sMulA ((S6 .sTmp2).reverse.map id ++ S6 .sMulA))
      .sMulB ((S6 .sTmp2).reverse.map id ++ S6 .sMulB) = S7 := by
    funext j
    by_cases h1 : j = .sMulB
    · subst h1; simp [S7, S6, S5, S4]
    · by_cases h2 : j = .sMulA
      · subst h2; simp [S7, S6, S5, S4]
      · by_cases h3 : j = .sTmp2
        · subst h3; simp [S7, S6]
        · by_cases h4 : j = .sA
          · subst h4; simp [S7, S6]
          · by_cases h5 : j = .sTmp
            · subst h5; simp [S7, S6]
            · by_cases h6 : j = .sR
              · subst h6; simp [S7, S6, S5]
              · by_cases h7 : j = .sM
                · subst h7; simp [S7, S6, S5, S4]
                · simp [S7, S6, S5, S4, h1, h2, h3, h4, h5, h6, h7]
  simp only [List.map_id, List.map_id'] at hS7 hr7
  rw [hS7] at hr7
  -- Call mul (s^2)
  let v7 : FState := { v4 with b1 := none, rMul := 1 }
  have hr8 : Run fProg 1 ⟨some .phase1CallMul, { v4 with b1 := none }, S7⟩
      ⟨some .mulLoop, v7, S7⟩ := Run.single (by simp [fProg, v7])
  obtain ⟨tMul1, htMul1, v8, hr9, _, _, _⟩ :=
    doMul_run v7 S7 (by simp [S7]) (by simp [S7]) (by simp [S7]) (by simp [S7])
      (by simp [S7]) (by simp [S7])
  set s2Bits := mulBits sBits sBits
  have hs2_val : val s2Bits = Nat.sqrt M * Nat.sqrt M := by
    rw [mulBits_val, hs_val]
  have hs2_len : s2Bits.length ≤ 6 * L := by
    have h : s2Bits.length ≤ _ := mulBits_length_le sBits sBits
    omega
  let S8 := update (update (update emptyStk .sM m) .sA sBits) .sMulRes s2Bits
  have hS8 : update (update (update S7 .sMulA []) .sMulB []) .sMulRes
      (mulBits (S7 .sMulA) (S7 .sMulB)) = S8 := by
    funext j
    by_cases h1 : j = .sMulRes
    · subst h1; simp [S8, S7, s2Bits]
    · by_cases h2 : j = .sMulB
      · subst h2; simp [S8, S7]
      · by_cases h3 : j = .sMulA
        · subst h3; simp [S8, S7]
        · by_cases h4 : j = .sA
          · subst h4; simp [S8, S7]
          · by_cases h5 : j = .sM
            · subst h5; simp [S8, S7]
            · simp [S8, S7, h1, h2, h3, h4, h5]
  rw [hS8] at hr9
  -- Move sMulRes -> sSubA, copy sM -> sSubB, call sub (s^2 - M)
  have hr10 := revB_run (src := .sMulRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase1MoveS2_1) (next := .phase1MoveS2_2)
    (by decide) rfl v8 S8
  let S9 := update (update S8 .sMulRes []) .sTmp s2Bits.reverse
  have hS9 : update (update S8 .sMulRes []) .sTmp
      ((S8 .sMulRes).reverse.map id ++ S8 .sTmp) = S9 := by
    simp [S9, S8]
  simp only [List.map_id, List.map_id'] at hS9 hr10
  rw [hS9] at hr10
  have hr11 := revB_run (src := .sTmp) (dst := .sSubA) (hsrc := rfl) (hdst := rfl)
    (self := .phase1MoveS2_2) (next := .phase1CopyM1)
    (by decide) rfl { v8 with b1 := none } S9
  let S10 := update (update S9 .sTmp []) .sSubA s2Bits
  have hS10 : update (update S9 .sTmp []) .sSubA
      ((S9 .sTmp).reverse.map id ++ S9 .sSubA) = S10 := by
    simp [S10, S9, S8]
  simp only [List.map_id, List.map_id'] at hS10 hr11
  rw [hS10] at hr11
  have hr12 := copy2B_run (src := .sM) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .phase1CopyM1) (next := .phase1CopyM2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide)
    rfl { v8 with b1 := none } S10
  let S11 := update (update (update S10 .sM []) .sTmp m.reverse) .sTmp2 m.reverse
  have hS11 : update (update (update S10 .sM []) .sTmp ((S10 .sM).reverse.map id ++ S10 .sTmp))
      .sTmp2 ((S10 .sM).reverse.map id ++ S10 .sTmp2) = S11 := by simp [S11, S10, S9, S8]
  simp only [List.map_id, List.map_id'] at hS11 hr12
  rw [hS11] at hr12
  have hr13 := revB_run (src := .sTmp) (dst := .sM) (hsrc := rfl) (hdst := rfl)
    (self := .phase1CopyM2) (next := .phase1CopyM3)
    (by decide) rfl { v8 with b1 := none } S11
  let S12 := update (update S11 .sTmp []) .sM m
  have hS12 : update (update S11 .sTmp []) .sM ((S11 .sTmp).reverse.map id ++ S11 .sM) = S12 := by
    simp [S12, S11]
  simp only [List.map_id, List.map_id'] at hS12 hr13
  rw [hS12] at hr13
  have hr14 := revB_run (src := .sTmp2) (dst := .sSubB) (hsrc := rfl) (hdst := rfl)
    (self := .phase1CopyM3) (next := .phase1CallSub)
    (by decide) rfl { v8 with b1 := none } S12
  let S13 := update (update (update (update emptyStk .sM m) .sA sBits) .sSubA s2Bits)
    .sSubB m
  have hS13 : update (update S12 .sTmp2 []) .sSubB
      ((S12 .sTmp2).reverse.map id ++ S12 .sSubB) = S13 := by
    funext j
    by_cases h1 : j = .sSubB
    · subst h1; simp [S13, S12, S11, S10, S9, S8]
    · by_cases h2 : j = .sTmp2
      · subst h2; simp [S13, S12]
      · by_cases h3 : j = .sM
        · subst h3; simp [S13, S12]
        · by_cases h4 : j = .sTmp
          · subst h4; simp [S13, S12]
          · by_cases h5 : j = .sSubA
            · subst h5; simp [S13, S12, S11, S10]
            · by_cases h6 : j = .sMulRes
              · subst h6; simp [S13, S12, S11, S10, S9]
              · by_cases h7 : j = .sA
                · subst h7; simp [S13, S12, S11, S10, S9, S8]
                · simp [S13, S12, S11, S10, S9, S8, h1, h2, h3, h4, h5, h6, h7]
  simp only [List.map_id, List.map_id'] at hS13 hr14
  rw [hS13] at hr14
  let v13 : FState := { v8 with flag := false, b1 := none, rSub := 1 }
  have hr15 : Run fProg 1 ⟨some .phase1CallSub, { v8 with b1 := none }, S13⟩
      ⟨some .subLoop, v13, S13⟩ := Run.single (by simp [fProg, v13])
  obtain ⟨tSub1, htSub1, v14, hr16, hf14, _, _, _, _⟩ :=
    doSub_run v13 S13 rfl (by simp [S13]) (by simp [S13])
  have hr17 := clearB_run (k := .sSubRes) (hk := rfl) (self := .phase1ClearSubRes)
    (next := .phase1BranchEq) rfl v14
    (update (update (update S13 .sSubA []) .sSubB []) .sSubRes
      (subBits (S13 .sSubA) (S13 .sSubB)).2)
  let S14 := update (update emptyStk .sM m) .sA sBits
  have hS14 : update (update (update (update S13 .sSubA []) .sSubB []) .sSubRes
      (subBits (S13 .sSubA) (S13 .sSubB)).2) .sSubRes [] = S14 := by
    funext j
    by_cases h1 : j = .sSubRes
    · subst h1; simp [S14]
    · by_cases h2 : j = .sSubB
      · subst h2; simp [S14]
      · by_cases h3 : j = .sSubA
        · subst h3; simp [S14]
        · by_cases h4 : j = .sA
          · subst h4; simp [S14, S13]
          · by_cases h5 : j = .sM
            · subst h5; simp [S14, S13]
            · simp [S14, S13, h1, h2, h3, h4, h5]
  rw [hS14] at hr17
  have hS13A : S13 .sSubA = s2Bits := by simp [S13]
  have hS13B : S13 .sSubB = m := by simp [S13]
  rw [hS13A, hS13B] at hf14 htSub1
  -- Branch to compute A = if sqrt M * sqrt M = M then sqrt M else sqrt M + 1
  set ABits : List Bool := if (subBits s2Bits m).1 then addBits true sBits [] else sBits
  have hA_val : val ABits =
      if Nat.sqrt M * Nat.sqrt M = M then Nat.sqrt M else Nat.sqrt M + 1 := by
    have hle : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
    cases hbw : (subBits s2Bits m).1 with
    | false =>
      have hnotlt : ¬ (Nat.sqrt M * Nat.sqrt M < M) := by
        intro hlt
        have h1 : val s2Bits < val m := by rw [hs2_val, val_encodeNat]; exact hlt
        have := (subBits_borrow_iff s2Bits m).mpr h1
        rw [hbw] at this
        exact Bool.false_ne_true this
      have heq : Nat.sqrt M * Nat.sqrt M = M := by omega
      simp [ABits, hbw, heq, hs_val]
    | true =>
      have hlt : Nat.sqrt M * Nat.sqrt M < M := by
        have h1 := (subBits_borrow_iff s2Bits m).mp hbw
        rwa [hs2_val, val_encodeNat] at h1
      have hne : Nat.sqrt M * Nat.sqrt M ≠ M := by omega
      simp [ABits, hbw, hne, addBits_val, hs_val, val]
  have hA_len : ABits.length ≤ 2 * L + 1 := by
    cases hbw : (subBits s2Bits m).1 with
    | false => simp [ABits, hbw]; omega
    | true =>
      simp only [ABits, hbw, ↓reduceIte]
      have := addBits_length_le true sBits []
      simp only [List.length_nil, max_zero] at this
      omega
  have hPhase1To2 : ∃ tInc ≤ 12 * L + 20, ∃ v15,
      Run fProg tInc ⟨some .phase1BranchEq, { v14 with b1 := none }, S14⟩
        ⟨some .phase2Prep, v15, update (update emptyStk .sM m) .sA ABits⟩ := by
    cases hbw : (subBits s2Bits m).1 with
    | false =>
      refine ⟨1, by omega, { v14 with b1 := none }, ?_⟩
      simpa [ABits, hbw, S14] using
        (Run.single (by simp [fProg, hf14, hbw]) :
          Run fProg 1 ⟨some .phase1BranchEq, { v14 with b1 := none }, S14⟩
            ⟨some .phase2Prep, { v14 with b1 := none }, S14⟩)
    | true =>
      have ha0 : Run fProg 1 ⟨some .phase1BranchEq, { v14 with b1 := none }, S14⟩
          ⟨some .phase1MoveA1, { v14 with b1 := none }, S14⟩ :=
        Run.single (by simp [fProg, hf14, hbw])
      have ha1 := revB_run (src := .sA) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
        (self := .phase1MoveA1) (next := .phase1MoveA2)
        (by decide) rfl { v14 with b1 := none } S14
      let T1 := update (update S14 .sA []) .sTmp sBits.reverse
      have hT1 : update (update S14 .sA []) .sTmp ((S14 .sA).reverse.map id ++ S14 .sTmp) = T1 := by
        simp [T1, S14]
      simp only [List.map_id, List.map_id'] at hT1 ha1
      rw [hT1] at ha1
      have ha2 := revB_run (src := .sTmp) (dst := .sAddA) (hsrc := rfl) (hdst := rfl)
        (self := .phase1MoveA2) (next := .phase1CallInc)
        (by decide) rfl { v14 with b1 := none } T1
      let T2 := update (update T1 .sTmp []) .sAddA sBits
      have hT2 : update (update T1 .sTmp []) .sAddA
          ((T1 .sTmp).reverse.map id ++ T1 .sAddA) = T2 := by
        simp [T2, T1, S14]
      simp only [List.map_id, List.map_id'] at hT2 ha2
      rw [hT2] at ha2
      let vA : FState := { v14 with flag := true, b1 := none, rAdd := 2 }
      have ha3 : Run fProg 1 ⟨some .phase1CallInc, { v14 with b1 := none }, T2⟩
          ⟨some .addLoop, vA, T2⟩ := Run.single (by simp [fProg, vA])
      obtain ⟨tAdd, htAdd, vA1, ha4, _, _, _, _⟩ :=
        doAdd_run vA T2 (by simp [T2]) (by simp [T2, T1, S14])
      let T3 := update (update (update T2 .sAddA []) .sAddB []) .sAddRes ABits
      have hT3 : update (update (update T2 .sAddA []) .sAddB []) .sAddRes
          (addBits vA.flag (T2 .sAddA) (T2 .sAddB)) = T3 := by
        simp [T3, T2, T1, S14, vA, ABits, hbw]
      rw [hT3] at ha4
      have ha5 := revB_run (src := .sAddRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
        (self := .phase1StoreA1) (next := .phase1StoreA2)
        (by decide) rfl vA1 T3
      let T4 := update (update T3 .sAddRes []) .sTmp ABits.reverse
      have hT4 : update (update T3 .sAddRes []) .sTmp
          ((T3 .sAddRes).reverse.map id ++ T3 .sTmp) = T4 := by
        simp [T4, T3, T2]
      simp only [List.map_id, List.map_id'] at hT4 ha5
      rw [hT4] at ha5
      have ha6 := revB_run (src := .sTmp) (dst := .sA) (hsrc := rfl) (hdst := rfl)
        (self := .phase1StoreA2) (next := .phase2Prep)
        (by decide) rfl { vA1 with b1 := none } T4
      have hT5 : update (update T4 .sTmp []) .sA ((T4 .sTmp).reverse.map id ++ T4 .sA) =
          update (update emptyStk .sM m) .sA ABits := by
        funext j
        by_cases h1 : j = .sA
        · subst h1; simp [T4, T3, T2, T1]
        · by_cases h2 : j = .sTmp
          · subst h2; simp [T4]
          · by_cases h3 : j = .sAddRes
            · subst h3; simp [T4]
            · by_cases h4 : j = .sAddB
              · subst h4; simp [T4, T3]
              · by_cases h5 : j = .sAddA
                · subst h5; simp [T4, T3]
                · by_cases h6 : j = .sM
                  · subst h6; simp [T4, T3, T2, T1, S14]
                  · simp [T4, T3, T2, T1, S14, h1, h2, h3, h4, h5, h6]
      simp only [List.map_id, List.map_id'] at hT5 ha6
      rw [hT5] at ha6
      refine ⟨_, ?_, { vA1 with b1 := none },
        (((((ha0.trans ha1).trans ha2).trans ha3).trans ha4).trans ha5).trans ha6⟩
      have hT1 : (T1 .sTmp).length = sBits.length := by simp [T1, S14]
      have hT2A : (T2 .sAddA).length = sBits.length := by simp [T2, T1, S14]
      have hT2B : (T2 .sAddB).length = 0 := by simp [T2, T1, S14]
      have hT3l : (T3 .sAddRes).length = ABits.length := by simp [T3]
      have hT4l : (T4 .sTmp).length = ABits.length := by simp [T4]
      have hS14A : (S14 .sA).length = sBits.length := by simp [S14]
      rw [hT2A, hT2B] at htAdd
      rw [hS14A, hT1, hT3l, hT4l]
      omega
  obtain ⟨tInc, htInc, v15, hr18⟩ := hPhase1To2
  let S15 := update (update emptyStk .sM m) .sA ABits
  have hr01 :=
    hr0.trans hr1 |>.trans hr2 |>.trans hr3 |>.trans hr4 |>.trans hr5 |>.trans hr6 |>.trans
      hr7 |>.trans hr8 |>.trans hr9 |>.trans hr10 |>.trans hr11 |>.trans hr12 |>.trans
      hr13 |>.trans hr14 |>.trans hr15 |>.trans hr16 |>.trans hr17 |>.trans hr18
  refine ⟨ABits, v15, _, hA_val, hA_len, ?_, hr01⟩
  have hsub1_len : (subBits s2Bits m).2.length ≤ 6 * L := by
    rw [subBits_length]; omega
  have hS3x : (S3 .sX).length = L := by simp [S3, L]
  have hS7A : (S7 .sMulA).length = sBits.length := by simp [S7]
  have hS7B : (S7 .sMulB).length = sBits.length := by simp [S7]
  rw [hS3x] at htSq1
  rw [hS7A, hS7B] at htMul1
  have hmax1 : max s2Bits.length m.length ≤ 6 * L := Nat.max_le.mpr ⟨hs2_len, by omega⟩
  have hSq1_le : tSq1 ≤ 3000 * (L + 1) ^ 3 + 500 := by
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hL1 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    nlinarith
  have hMul1_le : tMul1 ≤ 500 * (L + 1) ^ 2 + 100 := by nlinarith
  simp only [S0, S1, S2, S4, S5, S6, S8, S9, S10, S11, S12, S13, hS0_inp, update_self,
    update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, List.length_reverse]
  have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL1 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) (L + 1)
  omega

private lemma fermatPhase2_run (M : ℕ) (ABits : List Bool) (v15 : FState)
    (hA_val : val ABits = (if M.sqrt * M.sqrt = M then M.sqrt else M.sqrt + 1))
    (hA_len : ABits.length ≤ 2 * (encodeNat M).length + 1) :
    ∃ (bBits : List Bool) (v27 : FState) (t2 : ℕ),
      val bBits = Nat.sqrt (val ABits ^ 2 - M) ∧
      bBits.length ≤ 12 * (encodeNat M).length + 6 ∧
      t2 ≤ 400000 * ((encodeNat M).length + 1) ^ 3 + 1000 ∧
      Run fProg t2
        ⟨some .phase2Prep, v15,
          update (update emptyStk .sM (encodeNat M)) .sA ABits⟩
        ⟨some .phase3CopyA1, v27,
          update (update emptyStk .sA ABits) .sR bBits⟩ := by
  set m := encodeNat M
  set L := m.length
  let S15 := update (update emptyStk .sM m) .sA ABits
  -- Phase 2: A^2, D = A^2 - M, b = sqrt(D)
  have hr19 := copy2B_run (src := .sA) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .phase2Prep) (next := .phase2CopyA1)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v15 S15
  let S16 := update (update (update S15 .sA []) .sTmp ABits.reverse) .sTmp2 ABits.reverse
  have hS16 : update (update (update S15 .sA []) .sTmp ((S15 .sA).reverse.map id ++ S15 .sTmp))
      .sTmp2 ((S15 .sA).reverse.map id ++ S15 .sTmp2) = S16 := by simp [S16, S15]
  simp only [List.map_id, List.map_id'] at hS16 hr19
  rw [hS16] at hr19
  have hr20 := revB_run (src := .sTmp) (dst := .sA) (hsrc := rfl) (hdst := rfl)
    (self := .phase2CopyA1) (next := .phase2CopyA2)
    (by decide) rfl { v15 with b1 := none } S16
  let S17 := update (update S16 .sTmp []) .sA ABits
  have hS17 : update (update S16 .sTmp []) .sA ((S16 .sTmp).reverse.map id ++ S16 .sA) = S17 := by
    simp [S17, S16]
  simp only [List.map_id, List.map_id'] at hS17 hr20
  rw [hS17] at hr20
  have hr21 := copy2B_run (src := .sTmp2) (d1 := .sMulA) (d2 := .sMulB)
    (self := .phase2CopyA2) (next := .phase2CallMul)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide)
    rfl { v15 with b1 := none } S17
  let S18 := update (update (update (update emptyStk .sM m) .sA ABits) .sMulA ABits)
    .sMulB ABits
  have hS18 : update (update (update S17 .sTmp2 []) .sMulA
      ((S17 .sTmp2).reverse.map id ++ S17 .sMulA))
      .sMulB ((S17 .sTmp2).reverse.map id ++ S17 .sMulB) = S18 := by
    funext j
    by_cases h1 : j = .sMulB
    · subst h1; simp [S18, S17, S16, S15]
    · by_cases h2 : j = .sMulA
      · subst h2; simp [S18, S17, S16, S15]
      · by_cases h3 : j = .sTmp2
        · subst h3; simp [S18, S17]
        · by_cases h4 : j = .sA
          · subst h4; simp [S18, S17]
          · by_cases h5 : j = .sTmp
            · subst h5; simp [S18, S17]
            · by_cases h6 : j = .sM
              · subst h6; simp [S18, S17, S16, S15]
              · simp [S18, S17, S16, S15, h1, h2, h3, h4, h5, h6]
  simp only [List.map_id, List.map_id'] at hS18 hr21
  rw [hS18] at hr21
  let v18 : FState := { v15 with b1 := none, rMul := 2 }
  have hr22 : Run fProg 1 ⟨some .phase2CallMul, { v15 with b1 := none }, S18⟩
      ⟨some .mulLoop, v18, S18⟩ := Run.single (by simp [fProg, v18])
  obtain ⟨tMul2, htMul2, v19, hr23, _, _, _⟩ :=
    doMul_run v18 S18 (by simp [S18]) (by simp [S18]) (by simp [S18]) (by simp [S18])
      (by simp [S18]) (by simp [S18])
  set A2Bits := mulBits ABits ABits
  have hA2_val : val A2Bits = (val ABits) ^ 2 := by rw [mulBits_val, sq]
  have hA2_len : A2Bits.length ≤ 6 * L + 3 := by
    have h : A2Bits.length ≤ _ := mulBits_length_le ABits ABits
    omega
  let S19 := update (update (update emptyStk .sM m) .sA ABits) .sMulRes A2Bits
  have hS19 : update (update (update S18 .sMulA []) .sMulB []) .sMulRes
      (mulBits (S18 .sMulA) (S18 .sMulB)) = S19 := by
    funext j
    by_cases h1 : j = .sMulRes
    · subst h1; simp [S19, S18, A2Bits]
    · by_cases h2 : j = .sMulB
      · subst h2; simp [S19, S18]
      · by_cases h3 : j = .sMulA
        · subst h3; simp [S19, S18]
        · by_cases h4 : j = .sA
          · subst h4; simp [S19, S18]
          · by_cases h5 : j = .sM
            · subst h5; simp [S19, S18]
            · simp [S19, S18, h1, h2, h3, h4, h5]
  rw [hS19] at hr23
  -- Move sMulRes -> sSubA, sM -> sSubB, call sub (D = A^2 - M)
  have hr24 := revB_run (src := .sMulRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase2MoveA2_1) (next := .phase2MoveA2_2)
    (by decide) rfl v19 S19
  let S20 := update (update S19 .sMulRes []) .sTmp A2Bits.reverse
  have hS20 : update (update S19 .sMulRes []) .sTmp
      ((S19 .sMulRes).reverse.map id ++ S19 .sTmp) = S20 := by
    simp [S20, S19]
  simp only [List.map_id, List.map_id'] at hS20 hr24
  rw [hS20] at hr24
  have hr25 := revB_run (src := .sTmp) (dst := .sSubA) (hsrc := rfl) (hdst := rfl)
    (self := .phase2MoveA2_2) (next := .phase2MoveM1)
    (by decide) rfl { v19 with b1 := none } S20
  let S21 := update (update S20 .sTmp []) .sSubA A2Bits
  have hS21 : update (update S20 .sTmp []) .sSubA
      ((S20 .sTmp).reverse.map id ++ S20 .sSubA) = S21 := by
    simp [S21, S20, S19]
  simp only [List.map_id, List.map_id'] at hS21 hr25
  rw [hS21] at hr25
  have hr26 := revB_run (src := .sM) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase2MoveM1) (next := .phase2MoveM2)
    (by decide) rfl { v19 with b1 := none } S21
  let S22 := update (update S21 .sM []) .sTmp m.reverse
  have hS22 : update (update S21 .sM []) .sTmp ((S21 .sM).reverse.map id ++ S21 .sTmp) = S22 := by
    simp [S22, S21, S20, S19]
  simp only [List.map_id, List.map_id'] at hS22 hr26
  rw [hS22] at hr26
  have hr27 := revB_run (src := .sTmp) (dst := .sSubB) (hsrc := rfl) (hdst := rfl)
    (self := .phase2MoveM2) (next := .phase2CallSub)
    (by decide) rfl { v19 with b1 := none } S22
  let S23 := update (update (update emptyStk .sA ABits) .sSubA A2Bits) .sSubB m
  have hS23 : update (update S22 .sTmp []) .sSubB
      ((S22 .sTmp).reverse.map id ++ S22 .sSubB) = S23 := by
    funext j
    by_cases h1 : j = .sSubB
    · subst h1; simp [S23, S22, S21, S20, S19]
    · by_cases h2 : j = .sTmp
      · subst h2; simp [S23, S22]
      · by_cases h3 : j = .sM
        · subst h3; simp [S23, S22]
        · by_cases h4 : j = .sSubA
          · subst h4; simp [S23, S22, S21]
          · by_cases h5 : j = .sMulRes
            · subst h5; simp [S23, S22, S21, S20]
            · by_cases h6 : j = .sA
              · subst h6; simp [S23, S22, S21, S20, S19]
              · simp [S23, S22, S21, S20, S19, h1, h2, h3, h4, h5, h6]
  simp only [List.map_id, List.map_id'] at hS23 hr27
  rw [hS23] at hr27
  let v23 : FState := { v19 with flag := false, b1 := none, rSub := 2 }
  have hr28 : Run fProg 1 ⟨some .phase2CallSub, { v19 with b1 := none }, S23⟩
      ⟨some .subLoop, v23, S23⟩ := Run.single (by simp [fProg, v23])
  obtain ⟨tSub2, htSub2, v24, hr29, _, _, _, _, _⟩ :=
    doSub_run v23 S23 rfl (by simp [S23]) (by simp [S23])
  set DBits := (subBits A2Bits m).2
  have hM_le_A2 : M ≤ val ABits ^ 2 := by
    rw [hA_val]
    split_ifs with h
    · rw [sq, h]
    · have hlt := Nat.lt_succ_sqrt M
      rw [sq]
      exact le_of_lt hlt
  have hD_val : val DBits = val ABits ^ 2 - M := by
    have hle : val m ≤ val A2Bits := by rw [val_encodeNat, hA2_val]; exact hM_le_A2
    rw [subBits_val A2Bits m hle, hA2_val, val_encodeNat]
  have hD_len : DBits.length ≤ 6 * L + 3 := by
    rw [subBits_length A2Bits m]
    omega
  let S24 := update (update emptyStk .sA ABits) .sSubRes DBits
  have hS24 : update (update (update S23 .sSubA []) .sSubB []) .sSubRes
      (subBits (S23 .sSubA) (S23 .sSubB)).2 = S24 := by
    funext j
    by_cases h1 : j = .sSubRes
    · subst h1; simp [S24, S23, DBits]
    · by_cases h2 : j = .sSubB
      · subst h2; simp [S24]
      · by_cases h3 : j = .sSubA
        · subst h3; simp [S24]
        · by_cases h4 : j = .sA
          · subst h4; simp [S24, S23]
          · simp [S24, S23, h1, h2, h3, h4]
  rw [hS24] at hr29
  -- Move DBits -> sX, call sqrt(D)
  have hr30 := revB_run (src := .sSubRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase2MoveD1) (next := .phase2MoveD2)
    (by decide) rfl v24 S24
  let S25 := update (update S24 .sSubRes []) .sTmp DBits.reverse
  have hS25 : update (update S24 .sSubRes []) .sTmp
      ((S24 .sSubRes).reverse.map id ++ S24 .sTmp) = S25 := by
    simp [S25, S24]
  simp only [List.map_id, List.map_id'] at hS25 hr30
  rw [hS25] at hr30
  have hr31 := revB_run (src := .sTmp) (dst := .sX) (hsrc := rfl) (hdst := rfl)
    (self := .phase2MoveD2) (next := .phase2CallSqrt)
    (by decide) rfl { v24 with b1 := none } S25
  let S26 := update (update emptyStk .sA ABits) .sX DBits
  have hS26 : update (update S25 .sTmp []) .sX ((S25 .sTmp).reverse.map id ++ S25 .sX) = S26 := by
    funext j
    by_cases h1 : j = .sX
    · subst h1; simp [S26, S25, S24]
    · by_cases h2 : j = .sTmp
      · subst h2; simp [S26, S25]
      · by_cases h3 : j = .sSubRes
        · subst h3; simp [S26, S25]
        · by_cases h4 : j = .sA
          · subst h4; simp [S26, S25, S24]
          · simp [S26, S25, S24, h1, h2, h3, h4]
  simp only [List.map_id, List.map_id'] at hS26 hr31
  rw [hS26] at hr31
  let v26 : FState := { v24 with b1 := none, rSqrt := true }
  have hr32 : Run fProg 1 ⟨some .phase2CallSqrt, { v24 with b1 := none }, S26⟩
      ⟨some .sqrtInit, v26, S26⟩ := Run.single (by simp [fProg, v26])
  obtain ⟨tSq2, htSq2, v27, hr33, _⟩ :=
    doSqrt_run v26 S26 (by simp [S26]) (by simp [S26]) (by simp [S26]) (by simp [S26])
      (by simp [S26]) (by simp [S26]) (by simp [S26]) (by simp [S26]) (by simp [S26])
      (by simp [S26]) (by simp [S26]) (by simp [S26]) (by simp [S26]) (by simp [S26])
  set bBits := isqrtBits DBits
  have hb_val : val bBits = Nat.sqrt (val ABits ^ 2 - M) := by
    rw [(isqrtBits_spec DBits).1, hD_val]
  have hb_len : bBits.length ≤ 12 * L + 6 := by
    have h : bBits.length ≤ 2 * DBits.length := (isqrtBits_spec DBits).2
    omega
  let S27 := update (update emptyStk .sA ABits) .sR bBits
  have hS27 : update (update S26 .sX []) .sR (isqrtBits (S26 .sX)) = S27 := by
    funext j
    by_cases h1 : j = .sR
    · subst h1; simp [S27, S26, bBits]
    · by_cases h2 : j = .sX
      · subst h2; simp [S27]
      · by_cases h3 : j = .sA
        · subst h3; simp [S27, S26]
        · simp [S27, S26, h1, h2, h3]
  rw [hS27] at hr33
  have hr2 :=
    hr19.trans hr20 |>.trans hr21 |>.trans hr22 |>.trans hr23 |>.trans hr24 |>.trans
      hr25 |>.trans hr26 |>.trans hr27 |>.trans hr28 |>.trans hr29 |>.trans hr30 |>.trans
      hr31 |>.trans hr32 |>.trans hr33
  refine ⟨bBits, v27, _, hb_val, hb_len, ?_, hr2⟩
  have hS18A : (S18 .sMulA).length = ABits.length := by simp [S18]
  have hS18B : (S18 .sMulB).length = ABits.length := by simp [S18]
  have hS23A : (S23 .sSubA).length = A2Bits.length := by simp [S23]
  have hS23B : (S23 .sSubB).length = L := by simp [S23, L]
  have hS26X : (S26 .sX).length = DBits.length := by simp [S26]
  rw [hS18A, hS18B] at htMul2
  rw [hS23A, hS23B] at htSub2
  rw [hS26X] at htSq2
  have hmax2 : max A2Bits.length L ≤ 6 * L + 3 := Nat.max_le.mpr ⟨hA2_len, by omega⟩
  have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL1 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) (L + 1)
  have hMul2_le : tMul2 ≤ 500 * (L + 1) ^ 2 + 200 := by
    have h1 : ABits.length + 1 ≤ 2 * (L + 1) := by omega
    have h2 : 12 * (ABits.length + ABits.length) + 20 ≤ 48 * (L + 1) + 20 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : 2 * (L + 1) * (48 * (L + 1) + 20) = 96 * (L + 1) ^ 2 + 40 * (L + 1) := by ring
    omega
  have hSq2_le : tSq2 ≤ 350000 * (L + 1) ^ 3 + 500 := by
    have h1 : DBits.length + 1 ≤ 6 * (L + 1) := by omega
    have h2 : 3 * DBits.length + 2 ≤ 18 * (L + 1) := by omega
    have h3 : (3 * DBits.length + 2) ^ 2 ≤ (18 * (L + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
    have h4 : (18 * (L + 1)) ^ 2 = 324 * (L + 1) ^ 2 := by ring
    have h5 : 100 * (3 * DBits.length + 2) ^ 2 + 110 ≤ 32400 * (L + 1) ^ 2 + 110 := by omega
    have h6 := Nat.mul_le_mul h1 h5
    have h7 : 6 * (L + 1) * (32400 * (L + 1) ^ 2 + 110) =
        194400 * (L + 1) ^ 3 + 660 * (L + 1) := by ring
    omega
  simp only [S15, S16, S17, S19, S20, S21, S22, S24, S25, update_self, update_of_ne, ne_eq,
    reduceCtorEq, not_false_eq_true, List.length_reverse]
  omega

private lemma fermatPhase3_run (M : ℕ) (ABits bBits : List Bool) (v27 : FState)
    (hA_val : val ABits = (if M.sqrt * M.sqrt = M then M.sqrt else M.sqrt + 1))
    (hA_len : ABits.length ≤ 2 * (encodeNat M).length + 1)
    (hb_val : val bBits = Nat.sqrt (val ABits ^ 2 - M))
    (hb_len : bBits.length ≤ 12 * (encodeNat M).length + 6) :
    ∃ t3 ≤ 1000 * ((encodeNat M).length + 1) + 500,
      Run fProg t3
        ⟨some .phase3CopyA1, v27,
          update (update emptyStk .sA ABits) .sR bBits⟩
        (haltList fermatTM2 ((encodingProd encodingNatBool encodingNatBool).encode
          (fermatFactor M))) := by
  set m := encodeNat M
  set L := m.length
  let S27 := update (update emptyStk .sA ABits) .sR bBits
  -- Phase 3: compute hi = A + b, strip, emit .inr; compute lo = A - b, strip, emit .inl; halt
  have hr34 := copy2B_run (src := .sA) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .phase3CopyA1) (next := .phase3CopyA2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide) rfl v27 S27
  let S28 := update (update (update S27 .sA []) .sTmp ABits.reverse) .sTmp2 ABits.reverse
  have hS28 : update (update (update S27 .sA []) .sTmp ((S27 .sA).reverse.map id ++ S27 .sTmp))
      .sTmp2 ((S27 .sA).reverse.map id ++ S27 .sTmp2) = S28 := by simp [S28, S27]
  simp only [List.map_id, List.map_id'] at hS28 hr34
  rw [hS28] at hr34
  have hr35 := revB_run (src := .sTmp) (dst := .sA) (hsrc := rfl) (hdst := rfl)
    (self := .phase3CopyA2) (next := .phase3CopyA3)
    (by decide) rfl { v27 with b1 := none } S28
  let S29 := update (update S28 .sTmp []) .sA ABits
  have hS29 : update (update S28 .sTmp []) .sA ((S28 .sTmp).reverse.map id ++ S28 .sA) = S29 := by
    simp [S29, S28]
  simp only [List.map_id, List.map_id'] at hS29 hr35
  rw [hS29] at hr35
  have hr36 := revB_run (src := .sTmp2) (dst := .sAddA) (hsrc := rfl) (hdst := rfl)
    (self := .phase3CopyA3) (next := .phase3CopyB1)
    (by decide) rfl { v27 with b1 := none } S29
  let S30 := update (update S29 .sTmp2 []) .sAddA ABits
  have hS30 : update (update S29 .sTmp2 []) .sAddA
      ((S29 .sTmp2).reverse.map id ++ S29 .sAddA) = S30 := by
    simp [S30, S29, S28, S27]
  simp only [List.map_id, List.map_id'] at hS30 hr36
  rw [hS30] at hr36
  have hr37 := copy2B_run (src := .sR) (d1 := .sTmp) (d2 := .sTmp2)
    (self := .phase3CopyB1) (next := .phase3CopyB2)
    (hsrc := rfl) (hd1 := rfl) (hd2 := rfl) (by decide) (by decide) (by decide)
    rfl { v27 with b1 := none } S30
  let S31 := update (update (update S30 .sR []) .sTmp bBits.reverse) .sTmp2 bBits.reverse
  have hS31 : update (update (update S30 .sR []) .sTmp ((S30 .sR).reverse.map id ++ S30 .sTmp))
      .sTmp2 ((S30 .sR).reverse.map id ++ S30 .sTmp2) = S31 := by simp [S31, S30, S29, S28, S27]
  simp only [List.map_id, List.map_id'] at hS31 hr37
  rw [hS31] at hr37
  have hr38 := revB_run (src := .sTmp) (dst := .sR) (hsrc := rfl) (hdst := rfl)
    (self := .phase3CopyB2) (next := .phase3CopyB3)
    (by decide) rfl { v27 with b1 := none } S31
  let S32 := update (update S31 .sTmp []) .sR bBits
  have hS32 : update (update S31 .sTmp []) .sR ((S31 .sTmp).reverse.map id ++ S31 .sR) = S32 := by
    simp [S32, S31]
  simp only [List.map_id, List.map_id'] at hS32 hr38
  rw [hS32] at hr38
  have hr39 := revB_run (src := .sTmp2) (dst := .sAddB) (hsrc := rfl) (hdst := rfl)
    (self := .phase3CopyB3) (next := .phase3CallAdd)
    (by decide) rfl { v27 with b1 := none } S32
  let S33 := update (update (update (update emptyStk .sA ABits) .sR bBits)
    .sAddA ABits) .sAddB bBits
  have hS33 : update (update S32 .sTmp2 []) .sAddB
      ((S32 .sTmp2).reverse.map id ++ S32 .sAddB) = S33 := by
    funext j
    by_cases h1 : j = .sAddB
    · subst h1; simp [S33, S32, S31, S30, S29, S28, S27]
    · by_cases h2 : j = .sTmp2
      · subst h2; simp [S33, S32]
      · by_cases h3 : j = .sR
        · subst h3; simp [S33, S32]
        · by_cases h4 : j = .sTmp
          · subst h4; simp [S33, S32]
          · by_cases h5 : j = .sAddA
            · subst h5; simp [S33, S32, S31, S30]
            · by_cases h6 : j = .sA
              · subst h6; simp [S33, S32, S31, S30, S29]
              · simp [S33, S32, S31, S30, S29, S28, S27, h1, h2, h3, h4, h5, h6]
  simp only [List.map_id, List.map_id'] at hS33 hr39
  rw [hS33] at hr39
  let v33 : FState := { v27 with flag := false, b1 := none, rAdd := 3 }
  have hr40 : Run fProg 1 ⟨some .phase3CallAdd, { v27 with b1 := none }, S33⟩
      ⟨some .addLoop, v33, S33⟩ := Run.single (by simp [fProg, v33])
  obtain ⟨tAddHi, htAddHi, v34, hr41, _, _, _, _⟩ :=
    doAdd_run v33 S33 (by simp [S33]) (by simp [S33])
  set hiBits := addBits false ABits bBits
  have hhi_len : hiBits.length ≤ 12 * L + 7 := by
    have h : hiBits.length ≤ max ABits.length bBits.length + 1 :=
      addBits_length_le false ABits bBits
    omega
  let S34 := update (update (update emptyStk .sA ABits) .sR bBits) .sAddRes hiBits
  have hS34 : update (update (update S33 .sAddA []) .sAddB []) .sAddRes
      (addBits v33.flag (S33 .sAddA) (S33 .sAddB)) = S34 := by
    funext j
    by_cases h1 : j = .sAddRes
    · subst h1; simp [S34, S33, v33, hiBits]
    · by_cases h2 : j = .sAddB
      · subst h2; simp [S34]
      · by_cases h3 : j = .sAddA
        · subst h3; simp [S34]
        · by_cases h4 : j = .sR
          · subst h4; simp [S34, S33]
          · by_cases h5 : j = .sA
            · subst h5; simp [S34, S33]
            · simp [S34, S33, h1, h2, h3, h4, h5]
  rw [hS34] at hr41
  -- Rev, strip, emit hi (.inr)
  have hr42 := revB_run (src := .sAddRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase3RevHi) (next := .phase3StripHi)
    (by decide) rfl v34 S34
  let S35 := update (update S34 .sAddRes []) .sTmp hiBits.reverse
  have hS35 : update (update S34 .sAddRes []) .sTmp
      ((S34 .sAddRes).reverse.map id ++ S34 .sTmp) = S35 := by
    simp [S35, S34]
  simp only [List.map_id, List.map_id'] at hS35 hr42
  rw [hS35] at hr42
  obtain ⟨tStHi, htStHi, v35, hr43, _, _, _, _, _⟩ :=
    stripB_run (k := .sTmp) (hk := rfl) (self := .phase3StripHi) (next := .phase3EmitHi)
      rfl { v34 with b1 := none } S35
  let S36 := update S35 .sTmp (stripLeadFalse hiBits.reverse)
  have hS36 : update S35 .sTmp ((stripLeadFalse ((S35 .sTmp).map id)).map id) = S36 := by
    simp [S36, S35]
  simp only [List.map_id, List.map_id'] at hS36 hr43
  rw [hS36] at hr43
  have hr44 := emitOut_run (src := .sTmp) (hsrc := rfl) (tag := Sum.inr)
    (self := .phase3EmitHi) (next := .phase3MoveA1) (by decide) rfl v35 S36
  set hiOut : List (Bool ⊕ Bool) := (encodeNat (val ABits + val bBits)).map Sum.inr
  let S37 := update (update (update emptyStk .sA ABits) .sR bBits) .out hiOut
  have hS37 : update (update S36 .sTmp []) .out
      (((S36 .sTmp).map id).reverse.map Sum.inr ++ S36 .out) = S37 := by
    have hhi_enc : (stripLeadFalse hiBits.reverse).reverse = encodeNat (val ABits + val bBits) := by
      rw [stripLeadFalse_reverse_eq_encodeNat, addBits_val]
      simp
    funext j
    by_cases h1 : j = .out
    · subst h1; simp [S37, S36, S35, S34, hiOut, hhi_enc]
    · by_cases h2 : j = .sTmp
      · subst h2; simp [S37]
      · by_cases h3 : j = .sAddRes
        · subst h3; simp [S37, S36, S35]
        · by_cases h4 : j = .sR
          · subst h4; simp [S37, S36, S35, S34]
          · by_cases h5 : j = .sA
            · subst h5; simp [S37, S36, S35, S34]
            · simp [S37, S36, S35, S34, h1, h2, h3, h4, h5]
  simp only [List.map_id, List.map_id'] at hS37 hr44
  rw [hS37] at hr44
  -- Move sA -> sSubA, sR -> sSubB, call sub (lo = A - b)
  have hr45 := revB_run (src := .sA) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase3MoveA1) (next := .phase3MoveA2)
    (by decide) rfl { v35 with b1 := none } S37
  let S38 := update (update S37 .sA []) .sTmp ABits.reverse
  have hS38 : update (update S37 .sA []) .sTmp ((S37 .sA).reverse.map id ++ S37 .sTmp) = S38 := by
    simp [S38, S37]
  simp only [List.map_id, List.map_id'] at hS38 hr45
  rw [hS38] at hr45
  have hr46 := revB_run (src := .sTmp) (dst := .sSubA) (hsrc := rfl) (hdst := rfl)
    (self := .phase3MoveA2) (next := .phase3MoveB1)
    (by decide) rfl { v35 with b1 := none } S38
  let S39 := update (update S38 .sTmp []) .sSubA ABits
  have hS39 : update (update S38 .sTmp []) .sSubA
      ((S38 .sTmp).reverse.map id ++ S38 .sSubA) = S39 := by
    simp [S39, S38, S37]
  simp only [List.map_id, List.map_id'] at hS39 hr46
  rw [hS39] at hr46
  have hr47 := revB_run (src := .sR) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase3MoveB1) (next := .phase3MoveB2)
    (by decide) rfl { v35 with b1 := none } S39
  let S40 := update (update S39 .sR []) .sTmp bBits.reverse
  have hS40 : update (update S39 .sR []) .sTmp ((S39 .sR).reverse.map id ++ S39 .sTmp) = S40 := by
    simp [S40, S39, S38, S37]
  simp only [List.map_id, List.map_id'] at hS40 hr47
  rw [hS40] at hr47
  have hr48 := revB_run (src := .sTmp) (dst := .sSubB) (hsrc := rfl) (hdst := rfl)
    (self := .phase3MoveB2) (next := .phase3CallSub)
    (by decide) rfl { v35 with b1 := none } S40
  let S41 := update (update (update emptyStk .out hiOut) .sSubA ABits) .sSubB bBits
  have hS41 : update (update S40 .sTmp []) .sSubB
      ((S40 .sTmp).reverse.map id ++ S40 .sSubB) = S41 := by
    funext j
    by_cases h1 : j = .sSubB
    · subst h1; simp [S41, S40, S39, S38, S37]
    · by_cases h2 : j = .sTmp
      · subst h2; simp [S41, S40]
      · by_cases h3 : j = .sR
        · subst h3; simp [S41, S40]
        · by_cases h4 : j = .sSubA
          · subst h4; simp [S41, S40, S39]
          · by_cases h5 : j = .sA
            · subst h5; simp [S41, S40, S39, S38]
            · by_cases h6 : j = .out
              · subst h6; simp [S41, S40, S39, S38, S37]
              · simp [S41, S40, S39, S38, S37, h1, h2, h3, h4, h5, h6]
  simp only [List.map_id, List.map_id'] at hS41 hr48
  rw [hS41] at hr48
  let v41 : FState := { v35 with flag := false, b1 := none, rSub := 3 }
  have hr49 : Run fProg 1 ⟨some .phase3CallSub, { v35 with b1 := none }, S41⟩
      ⟨some .subLoop, v41, S41⟩ := Run.single (by simp [fProg, v41])
  obtain ⟨tSubLo, htSubLo, v42, hr50, _, _, _, _, _⟩ :=
    doSub_run v41 S41 rfl (by simp [S41]) (by simp [S41])
  set loBits := (subBits ABits bBits).2
  have hb_le_A : val bBits ≤ val ABits := by
    rw [hb_val]
    calc Nat.sqrt (val ABits ^ 2 - M)
      _ ≤ Nat.sqrt (val ABits * val ABits) := Nat.sqrt_le_sqrt (by rw [sq]; exact Nat.sub_le _ _)
      _ = val ABits := Nat.sqrt_eq (val ABits)
  have hlo_len : loBits.length ≤ 12 * L + 6 := by
    rw [subBits_length ABits bBits]
    omega
  let S42 := update (update emptyStk .out hiOut) .sSubRes loBits
  have hS42 : update (update (update S41 .sSubA []) .sSubB []) .sSubRes
      (subBits (S41 .sSubA) (S41 .sSubB)).2 = S42 := by
    funext j
    by_cases h1 : j = .sSubRes
    · subst h1; simp [S42, S41, loBits]
    · by_cases h2 : j = .sSubB
      · subst h2; simp [S42]
      · by_cases h3 : j = .sSubA
        · subst h3; simp [S42]
        · by_cases h4 : j = .out
          · subst h4; simp [S42, S41]
          · simp [S42, S41, h1, h2, h3, h4]
  rw [hS42] at hr50
  -- Rev, strip, emit lo (.inl), finish
  have hr51 := revB_run (src := .sSubRes) (dst := .sTmp) (hsrc := rfl) (hdst := rfl)
    (self := .phase3RevLo) (next := .phase3StripLo)
    (by decide) rfl v42 S42
  let S43 := update (update S42 .sSubRes []) .sTmp loBits.reverse
  have hS43 : update (update S42 .sSubRes []) .sTmp
      ((S42 .sSubRes).reverse.map id ++ S42 .sTmp) = S43 := by
    simp [S43, S42]
  simp only [List.map_id, List.map_id'] at hS43 hr51
  rw [hS43] at hr51
  obtain ⟨tStLo, htStLo, v43, hr52, _, _, _, _, _⟩ :=
    stripB_run (k := .sTmp) (hk := rfl) (self := .phase3StripLo) (next := .phase3EmitLo)
      rfl { v42 with b1 := none } S43
  let S44 := update S43 .sTmp (stripLeadFalse loBits.reverse)
  have hS44 : update S43 .sTmp ((stripLeadFalse ((S43 .sTmp).map id)).map id) = S44 := by
    simp [S44, S43]
  simp only [List.map_id, List.map_id'] at hS44 hr52
  rw [hS44] at hr52
  have hr53 := emitOut_run (src := .sTmp) (hsrc := rfl) (tag := Sum.inl)
    (self := .phase3EmitLo) (next := .finish) (by decide) rfl v43 S44
  set fullOut := (encodingProd encodingNatBool encodingNatBool).encode (fermatFactor M)
  have hS45 : update (update S44 .sTmp []) .out
      (((S44 .sTmp).map id).reverse.map Sum.inl ++ S44 .out) =
      (haltList fermatTM2 fullOut).stk := by
    have hlo_enc : (stripLeadFalse loBits.reverse).reverse = encodeNat (val ABits - val bBits) := by
      rw [stripLeadFalse_reverse_eq_encodeNat, subBits_val ABits bBits hb_le_A]
    have hfull : (encodeNat (val ABits - val bBits)).map Sum.inl ++ hiOut = fullOut := by
      simp [fullOut, encodingProd, encodingNatBool, fermatFactor, hiOut, hA_val, hb_val]
    funext j
    by_cases h1 : j = .out
    · subst h1
      simp only [S44, S43, S42, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.map_id, hlo_enc, hfull, haltList, fermatTM2]
      rfl
    · by_cases h2 : j = .sTmp
      · subst h2; simp [haltList, fermatTM2]
      · by_cases h3 : j = .sSubRes
        · subst h3; simp [S44, S43, haltList, fermatTM2]
        · simp [S44, S43, S42, haltList, fermatTM2, h1, h2, h3]
  simp only [List.map_id, List.map_id'] at hS45 hr53
  rw [hS45] at hr53
  have hr54 : Run fProg 1 ⟨some .finish, { v43 with b1 := none }, (haltList fermatTM2 fullOut).stk⟩
      (haltList fermatTM2 fullOut) :=
    Run.single (by simp [fProg, haltList, fermatTM2])
  have hr3 :=
    hr34.trans hr35 |>.trans hr36 |>.trans hr37 |>.trans hr38 |>.trans hr39 |>.trans
      hr40 |>.trans hr41 |>.trans hr42 |>.trans hr43 |>.trans hr44 |>.trans hr45 |>.trans
      hr46 |>.trans hr47 |>.trans hr48 |>.trans hr49 |>.trans hr50 |>.trans hr51 |>.trans
      hr52 |>.trans hr53 |>.trans hr54
  refine ⟨_, ?_, hr3⟩
  have hstHi_len : (stripLeadFalse hiBits.reverse).length ≤ hiBits.length := by
    simpa using stripLeadFalse_length_le hiBits.reverse
  have hstLo_len : (stripLeadFalse loBits.reverse).length ≤ loBits.length := by
    simpa using stripLeadFalse_length_le loBits.reverse
  have hS33A : (S33 .sAddA).length = ABits.length := by simp [S33]
  have hS33B : (S33 .sAddB).length = bBits.length := by simp [S33]
  have hS35T : (S35 .sTmp).length = hiBits.length := by simp [S35]
  have hS41A : (S41 .sSubA).length = ABits.length := by simp [S41]
  have hS41B : (S41 .sSubB).length = bBits.length := by simp [S41]
  have hS43T : (S43 .sTmp).length = loBits.length := by simp [S43]
  rw [hS33A, hS33B] at htAddHi
  rw [hS35T] at htStHi
  rw [hS41A, hS41B] at htSubLo
  rw [hS43T] at htStLo
  have hmax3 : max ABits.length bBits.length ≤ 12 * L + 6 := Nat.max_le.mpr ⟨by omega, hb_len⟩
  simp only [S27, S28, S29, S30, S31, S32, S34, S36, S37, S38, S39, S40, S42, S44, update_self,
    update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, List.length_reverse]
  omega

private lemma fermatTM2_run (M : ℕ) :
    ∃ t ≤ 1000000 * ((encodeNat M).length + 1) ^ 4,
      Run fProg t (initList fermatTM2 (encodeNat M))
        (haltList fermatTM2 ((encodingProd encodingNatBool encodingNatBool).encode
          (fermatFactor M))) := by
  set L := (encodeNat M).length
  obtain ⟨ABits, v15, t01, hA_val, hA_len, ht01, hr01⟩ := fermatPhase01_run M
  obtain ⟨bBits, v27, t2, hb_val, hb_len, ht2, hr2⟩ :=
    fermatPhase2_run M ABits v15 hA_val hA_len
  obtain ⟨t3, ht3, hr3⟩ := fermatPhase3_run M ABits bBits v27 hA_val hA_len hb_val hb_len
  refine ⟨t01 + t2 + t3, ?_, (hr01.trans hr2).trans hr3⟩
  have hL4 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL1 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) (L + 1)
  nlinarith

private noncomputable def fermatFactorComputableInPolyTime :
    TM2ComputableInPolyTime Computability.encodeNat
      (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode fermatFactor where
  tm := fermatTM2
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := Polynomial.C 1000000 * (Polynomial.X + 1) ^ 4
  outputsFun M :=
    let h := fermatTM2_run M
    let t := Classical.choose h
    let ht := (Classical.choose_spec h).1
    let hrun := (Classical.choose_spec h).2
    ⟨⟨t, by
        have hin : List.map (Equiv.refl Bool).invFun (encodeNat M) = encodeNat M := List.map_id _
        have hout : List.map (Equiv.refl (Bool ⊕ Bool)).invFun
            ((encodingProd encodingNatBool encodingNatBool).encode (fermatFactor M)) =
            (encodingProd encodingNatBool encodingNatBool).encode (fermatFactor M) := List.map_id _
        change (flip Option.bind fermatTM2.step)^[t]
          (some (initList fermatTM2 (List.map (Equiv.refl Bool).invFun (encodeNat M)))) =
          some (haltList fermatTM2 (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
            ((encodingProd encodingNatBool encodingNatBool).encode (fermatFactor M))))
        rw [hin, hout]
        exact hrun⟩,
      by simpa [t, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one] using ht⟩

set_option linter.unusedVariables false in
/-- **Fermat factoring of RSA moduli with close primes.** For an RSA key with distinct primes
$p,q$ and modulus $N=pq$, the gap $(p+q)/2-\sqrt N$ is strictly positive and strictly less than
$(p-q)^2/(8\sqrt N)$. If the primes are odd and $|p-q|<2N^{1/4}$, then
$A=\lceil\sqrt N\rceil=(p+q)/2$, the roots of $X^2-2AX+N$ over $\mathbb Z$, counted with
multiplicity, are $p,q$, and the first step of Fermat's method returns their ordered pair.
Consequently this algorithm wins `factorGame` with probability one for every distribution
supported on such keys and every nonempty finite coin type.

The same `fermatFactor` function is computable by a fixed deterministic multi-stack Turing
machine in time polynomial in the binary input length, hence polynomial in $\log N$.
Input uses Mathlib's binary natural-number encoding; output uses its product encoding of
two binary natural numbers. The time bound covers all natural inputs.

Source: B. de Weger, "Cryptanalysis of RSA with Small Prime Difference", Applicable Algebra in
Engineering, Communication and Computing 13 (2002), 17–28, Sections 2 and 3. -/
public theorem fermat_factoring_close_primes :
    (∀ key : Key,
      0 < ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) ∧
        ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) <
          ((key.p : ℝ) - key.q) ^ 2 / (8 * √(key.n : ℝ))) ∧
    (∀ (key : Key) (hp : Odd key.p) (hq : Odd key.q)
      (hclose : |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)),
      (⌈√(key.n : ℝ)⌉₊ : ℝ) = ((key.p : ℝ) + key.q) / 2 ∧
        (X ^ 2 - C (2 * (⌈√(key.n : ℝ)⌉₊ : ℤ)) * X + C (key.n : ℤ)).roots =
          {(key.p : ℤ), (key.q : ℤ)} ∧
        fermatFactor key.n = (min key.p key.q, max key.p key.q)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S] (gen : PMF Key)
      (hgen : ∀ key ∈ gen.support, Odd key.p ∧ Odd key.q ∧
        |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)),
      factorGame gen (fun N (_ : S) => fermatFactor N) = PMF.pure true) ∧
    Nonempty (Turing.TM2ComputableInPolyTime Computability.encodeNat
      (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode fermatFactor) := by
  have hbase := Cslib.Crypto.PublicKey.RSA.fermat_factoring_close_primes (S := Unit)
  refine ⟨hbase.1, hbase.2.1, ?_, ⟨fermatFactorComputableInPolyTime⟩⟩
  intro S _ _ gen hgen
  exact Cslib.Crypto.PublicKey.RSA.factorGame_fermatFactor gen hgen

end Cslib.Crypto.PublicKey.RSA.FermatFactoringWanted

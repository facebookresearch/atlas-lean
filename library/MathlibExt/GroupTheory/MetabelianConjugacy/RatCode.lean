/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Codes for rational numbers

Rational numbers coded by triples of natural numbers, with arithmetic and comparisons that
are primitive recursive on the codes.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode

/-- A code for the integer `a - b`. -/
abbrev Zc := ℕ × ℕ

/-- The integer coded by a pair of natural numbers. -/
def zval (z : Zc) : ℤ := (z.1 : ℤ) - z.2

/-- A code for the rational number `(a - b) / (d + 1)`. -/
abbrev Qc := Zc × ℕ

/-- The rational number coded by a triple. -/
def qval (x : Qc) : ℚ := (zval x.1 : ℚ) / ((x.2 : ℚ) + 1)

/-- Sum of integer codes. -/
def zadd (x y : Zc) : Zc := (x.1 + y.1, x.2 + y.2)
/-- Product of integer codes. -/
def zmul (x y : Zc) : Zc := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
/-- Negation of an integer code. -/
def zneg (x : Zc) : Zc := (x.2, x.1)

/-- Sum of rational codes. -/
def qadd (x y : Qc) : Qc :=
  (zadd (zmul x.1 (y.2 + 1, 0)) (zmul y.1 (x.2 + 1, 0)), x.2 * y.2 + x.2 + y.2)
/-- Product of rational codes. -/
def qmul (x y : Qc) : Qc := (zmul x.1 y.1, x.2 * y.2 + x.2 + y.2)
/-- Negation of a rational code. -/
def qneg (x : Qc) : Qc := (zneg x.1, x.2)
/-- The code of zero. -/
def qzero : Qc := ((0, 0), 0)
/-- The code of one. -/
def qone : Qc := ((1, 0), 0)
/-- The code of an integer. -/
def qofZ (z : Zc) : Qc := (z, 0)
/-- The code of the absolute value. -/
def qabs (x : Qc) : Qc := (if x.1.2 ≤ x.1.1 then (x.1.1 - x.1.2, 0) else (x.1.2 - x.1.1, 0), x.2)
/-- Strict comparison of rational codes. -/
def qlt (x y : Qc) : Prop :=
  x.1.1 * (y.2 + 1) + y.1.2 * (x.2 + 1) < y.1.1 * (x.2 + 1) + x.1.2 * (y.2 + 1)
/-- Comparison of rational codes. -/
def qle (x y : Qc) : Prop :=
  x.1.1 * (y.2 + 1) + y.1.2 * (x.2 + 1) ≤ y.1.1 * (x.2 + 1) + x.1.2 * (y.2 + 1)
/-- Equality of the coded rational numbers. -/
def qeq (x y : Qc) : Prop :=
  x.1.1 * (y.2 + 1) + y.1.2 * (x.2 + 1) = y.1.1 * (x.2 + 1) + x.1.2 * (y.2 + 1)

/-- The sum of integer codes has the sum of their values as its value. -/
theorem zval_zadd (x y : Zc) : zval (zadd x y) = zval x + zval y := by
  simp [zval, zadd]; ring
/-- The product of integer codes has the product of their values as its value. -/
theorem zval_zmul (x y : Zc) : zval (zmul x y) = zval x * zval y := by
  simp [zval, zmul]; ring
/-- The negation of an integer code has the negated value. -/
theorem zval_zneg (x : Zc) : zval (zneg x) = -zval x := by
  simp [zval, zneg]

private theorem den_pos (x : Qc) : (0 : ℚ) < (x.2 : ℚ) + 1 := by positivity

private theorem den_mul (x y : Qc) :
    (((x.2 * y.2 + x.2 + y.2 : ℕ) : ℚ) + 1) = ((x.2 : ℚ) + 1) * ((y.2 : ℚ) + 1) := by
  push_cast; ring

/-- The sum of rational codes has the sum of their values as its value. -/
theorem qval_qadd (x y : Qc) : qval (qadd x y) = qval x + qval y := by
  have hx := den_pos x
  have hy := den_pos y
  have h1 : zval (zadd (zmul x.1 (y.2 + 1, 0)) (zmul y.1 (x.2 + 1, 0))) =
      zval x.1 * ((y.2 : ℤ) + 1) + zval y.1 * ((x.2 : ℤ) + 1) := by
    rw [zval_zadd, zval_zmul, zval_zmul]; simp [zval]
  unfold qval qadd
  rw [h1, den_mul]
  push_cast
  field_simp

/-- The product of rational codes has the product of their values as its value. -/
theorem qval_qmul (x y : Qc) : qval (qmul x y) = qval x * qval y := by
  have hx := den_pos x
  have hy := den_pos y
  unfold qval qmul
  rw [zval_zmul, den_mul]
  push_cast
  field_simp

/-- The negation of a rational code has the negated value. -/
theorem qval_qneg (x : Qc) : qval (qneg x) = -qval x := by
  unfold qval qneg; rw [zval_zneg]; push_cast; ring

/-- The code of zero has value zero. -/
@[simp] theorem qval_qzero : qval qzero = 0 := by simp [qval, qzero, zval]
/-- The code of one has value one. -/
@[simp] theorem qval_qone : qval qone = 1 := by simp [qval, qone, zval]

/-- The rational code of an integer code has the same value. -/
theorem qval_qofZ (z : Zc) : qval (qofZ z) = zval z := by simp [qval, qofZ]

/-- The absolute value code has the absolute value as its value. -/
theorem qval_qabs (x : Qc) : qval (qabs x) = |qval x| := by
  have hx := den_pos x
  unfold qval qabs
  rw [abs_div, abs_of_pos hx]
  congr 1
  have hz : (zval x.1 : ℚ) = (x.1.1 : ℚ) - x.1.2 := by simp [zval]
  rw [hz]
  split_ifs with h
  · have h1 : (zval (x.1.1 - x.1.2, 0) : ℚ) = (x.1.1 : ℚ) - x.1.2 := by
      simp [zval, Nat.cast_sub h]
    rw [h1, abs_of_nonneg (by have : (x.1.2 : ℚ) ≤ x.1.1 := by exact_mod_cast h
                              linarith)]
  · have h' : x.1.1 ≤ x.1.2 := by omega
    have h1 : (zval (x.1.2 - x.1.1, 0) : ℚ) = (x.1.2 : ℚ) - x.1.1 := by
      simp [zval, Nat.cast_sub h']
    rw [h1, abs_of_nonpos (by have : (x.1.1 : ℚ) ≤ x.1.2 := by exact_mod_cast h'
                              linarith)]
    ring

private theorem cross_iff (x y : Qc) :
    qval x < qval y ↔ (zval x.1 : ℚ) * ((y.2 : ℚ) + 1) < (zval y.1 : ℚ) * ((x.2 : ℚ) + 1) := by
  unfold qval
  rw [div_lt_div_iff₀ (den_pos x) (den_pos y)]

private theorem cross_le_iff (x y : Qc) :
    qval x ≤ qval y ↔ (zval x.1 : ℚ) * ((y.2 : ℚ) + 1) ≤ (zval y.1 : ℚ) * ((x.2 : ℚ) + 1) := by
  unfold qval
  rw [div_le_div_iff₀ (den_pos x) (den_pos y)]

/-- Strict comparison of rational codes is strict comparison of their values. -/
theorem qlt_iff (x y : Qc) : qlt x y ↔ qval x < qval y := by
  rw [cross_iff]
  unfold qlt zval
  have e : ∀ a b c d : ℕ, ((a * (c + 1) + b * (d + 1) : ℕ) : ℚ) =
      (a : ℚ) * ((c : ℚ) + 1) + (b : ℚ) * ((d : ℚ) + 1) := by intros; push_cast; ring
  constructor
  · intro h
    have h' := (Nat.cast_lt (α := ℚ)).mpr h
    rw [e, e] at h'
    push_cast
    linarith
  · intro h
    push_cast at h
    have h' : ((x.1.1 * (y.2 + 1) + y.1.2 * (x.2 + 1) : ℕ) : ℚ) <
        ((y.1.1 * (x.2 + 1) + x.1.2 * (y.2 + 1) : ℕ) : ℚ) := by
      rw [e, e]; linarith
    exact_mod_cast h'

/-- Comparison of rational codes is comparison of their values. -/
theorem qle_iff (x y : Qc) : qle x y ↔ qval x ≤ qval y := by
  rw [cross_le_iff]
  unfold qle zval
  have e : ∀ a b c d : ℕ, ((a * (c + 1) + b * (d + 1) : ℕ) : ℚ) =
      (a : ℚ) * ((c : ℚ) + 1) + (b : ℚ) * ((d : ℚ) + 1) := by intros; push_cast; ring
  constructor
  · intro h
    have h' := (Nat.cast_le (α := ℚ)).mpr h
    rw [e, e] at h'
    push_cast
    linarith
  · intro h
    push_cast at h
    have h' : ((x.1.1 * (y.2 + 1) + y.1.2 * (x.2 + 1) : ℕ) : ℚ) ≤
        ((y.1.1 * (x.2 + 1) + x.1.2 * (y.2 + 1) : ℕ) : ℚ) := by
      rw [e, e]; linarith
    exact_mod_cast h'

/-- Equality test of rational codes is equality of their values. -/
theorem qeq_iff (x y : Qc) : qeq x y ↔ qval x = qval y := by
  have h1 := qle_iff x y
  have h2 := qle_iff y x
  unfold qle at h1 h2
  unfold qeq
  constructor
  · intro h
    exact le_antisymm (h1.mp h.le) (h2.mp (by omega))
  · intro h
    have a := h1.mpr h.le
    have b := h2.mpr h.ge
    omega

/-- Every rational number is the value of some code. -/
theorem qval_surjective : Function.Surjective qval := by
  intro t
  refine ⟨((t.num.toNat, (-t.num).toNat), t.den - 1), ?_⟩
  simp only [qval, zval]
  rw [Int.toNat_sub_toNat_neg]
  have h1 : ((t.den - 1 : ℕ) : ℚ) + 1 = t.den := by
    have := t.den_pos
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, Rat.num_div_den]

open Primrec in
/-- Addition of integer codes is primitive recursive. -/
theorem primrec_zadd : Primrec₂ zadd :=
  ((nat_add.comp (fst.comp fst) (fst.comp snd)).pair (nat_add.comp (snd.comp fst) (snd.comp snd)))

open Primrec in
/-- Multiplication of integer codes is primitive recursive. -/
theorem primrec_zmul : Primrec₂ zmul :=
  ((nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (snd.comp fst) (snd.comp snd))).pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd))))

open Primrec in
/-- Negation of integer codes is primitive recursive. -/
theorem primrec_zneg : Primrec zneg := snd.pair fst

open Primrec in
/-- Addition of rational codes is primitive recursive. -/
theorem primrec_qadd : Primrec₂ qadd :=
  (primrec_zadd.comp (primrec_zmul.comp (fst.comp fst)
      ((succ.comp (snd.comp snd)).pair (const 0)))
    (primrec_zmul.comp (fst.comp snd) ((succ.comp (snd.comp fst)).pair (const 0)))).pair
    (nat_add.comp (nat_add.comp (nat_mul.comp (snd.comp fst) (snd.comp snd)) (snd.comp fst))
      (snd.comp snd))

open Primrec in
/-- Multiplication of rational codes is primitive recursive. -/
theorem primrec_qmul : Primrec₂ qmul :=
  (primrec_zmul.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (nat_add.comp (nat_mul.comp (snd.comp fst) (snd.comp snd)) (snd.comp fst))
      (snd.comp snd))

open Primrec in
/-- Negation of rational codes is primitive recursive. -/
theorem primrec_qneg : Primrec qneg := (primrec_zneg.comp fst).pair snd

open Primrec in
/-- The absolute value of rational codes is primitive recursive. -/
theorem primrec_qabs : Primrec qabs := by
  refine (Primrec.ite (nat_le.comp (snd.comp fst) (fst.comp fst))
    ((nat_sub.comp (fst.comp fst) (snd.comp fst)).pair (const 0))
    ((nat_sub.comp (snd.comp fst) (fst.comp fst)).pair (const 0))).pair snd |>.of_eq ?_
  intro x
  simp only [qabs]

/-- Equality of the values of rational codes is decidable. -/
instance : DecidableRel qeq := fun x y => by unfold qeq; infer_instance

open Primrec in
/-- Strict comparison of rational codes is a primitive recursive relation. -/
theorem primrec_qlt : PrimrecRel qlt :=
  nat_lt.comp
    (nat_add.comp (nat_mul.comp (fst.comp (fst.comp fst)) (succ.comp (snd.comp snd)))
      (nat_mul.comp (snd.comp (fst.comp snd)) (succ.comp (snd.comp fst))))
    (nat_add.comp (nat_mul.comp (fst.comp (fst.comp snd)) (succ.comp (snd.comp fst)))
      (nat_mul.comp (snd.comp (fst.comp fst)) (succ.comp (snd.comp snd))))

open Primrec in
/-- Comparison of rational codes is a primitive recursive relation. -/
theorem primrec_qle : PrimrecRel qle :=
  nat_le.comp
    (nat_add.comp (nat_mul.comp (fst.comp (fst.comp fst)) (succ.comp (snd.comp snd)))
      (nat_mul.comp (snd.comp (fst.comp snd)) (succ.comp (snd.comp fst))))
    (nat_add.comp (nat_mul.comp (fst.comp (fst.comp snd)) (succ.comp (snd.comp fst)))
      (nat_mul.comp (snd.comp (fst.comp fst)) (succ.comp (snd.comp snd))))

open Primrec in
/-- Equality of the values of rational codes is a primitive recursive relation. -/
theorem primrec_qeq : PrimrecRel qeq :=
  Primrec.eq.comp
    (nat_add.comp (nat_mul.comp (fst.comp (fst.comp fst)) (succ.comp (snd.comp snd)))
      (nat_mul.comp (snd.comp (fst.comp snd)) (succ.comp (snd.comp fst))))
    (nat_add.comp (nat_mul.comp (fst.comp (fst.comp snd)) (succ.comp (snd.comp fst)))
      (nat_mul.comp (snd.comp (fst.comp fst)) (succ.comp (snd.comp snd))))

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode

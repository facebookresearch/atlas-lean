/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RingTheory.DeltaRing

/-!
# The Frobenius lift of a δ-ring commutes with δ

In every `δ`-ring `A` for a prime `p`, `δ (φ x) = φ (δ x)`, where `φ x = x ^ p + p * δ x` is the
Frobenius lift.
-/

open MvPolynomial MathlibExt.RingTheory

namespace DirectSummandAux.Internal

universe u

/-- The integral polynomial in `x = X 0` and `δ x = X 1` giving `δ (x ^ n)`. -/
private noncomputable def deltaPowPoly (p : ℕ) : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 0
  | n + 1 => X 0 ^ (n * p) * X 1 + X 0 ^ p * deltaPowPoly p n +
      (p : MvPolynomial (Fin 2) ℤ) * deltaPowPoly p n * X 1

private theorem delta_pow (p : ℕ) {A : Type u} [CommRing A] [DeltaRing p A]
    (x : A) (n : ℕ) :
    DeltaRing.delta p (x ^ n) = aeval ![x, DeltaRing.delta p x] (deltaPowPoly p n) := by
  induction n with
  | zero => simp [deltaPowPoly]
  | succ n ih =>
    rw [pow_succ, DeltaRing.delta_mul, ih, deltaPowPoly]
    simp only [map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_natCast]
    ring

private theorem natCast_mul_deltaPowPoly (p n : ℕ) :
    (p : MvPolynomial (Fin 2) ℤ) * deltaPowPoly p n =
      (X 0 ^ p + (p : MvPolynomial (Fin 2) ℤ) * X 1) ^ n - X 0 ^ (n * p) := by
  induction n with
  | zero => simp [deltaPowPoly]
  | succ n ih =>
    rw [deltaPowPoly]
    linear_combination (X 0 ^ p + (p : MvPolynomial (Fin 2) ℤ) * X 1) * ih

/-- The universal identity behind `δ (φ x) = φ (δ x)`. -/
private theorem deltaPowPoly_identity (p : ℕ) [hp : Fact p.Prime] :
    deltaPowPoly p p - (p : MvPolynomial (Fin 2) ℤ) ^ (p - 1) * X 1 ^ p +
      DeltaRing.addCorrection p (X 0 ^ p) ((p : MvPolynomial (Fin 2) ℤ) * X 1) = 0 := by
  have hne : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ), Ne, C_eq_zero]
    exact_mod_cast hp.out.ne_zero
  have hpp : (p : MvPolynomial (Fin 2) ℤ) * (p : MvPolynomial (Fin 2) ℤ) ^ (p - 1) =
      (p : MvPolynomial (Fin 2) ℤ) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
  apply mul_left_cancel₀ hne
  rw [mul_zero, mul_add, mul_sub, natCast_mul_deltaPowPoly, DeltaRing.natCast_mul_addCorrection]
  linear_combination (-(X 1 ^ p : MvPolynomial (Fin 2) ℤ)) * hpp

private theorem delta_natCast (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [DeltaRing p A]
    (n : ℕ) : DeltaRing.delta p (n : A) = ((DeltaRing.delta p (n : ℤ) : ℤ) : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := DeltaRing.map_addCorrection (p := p) (Int.castRingHom A) (n : ℤ) 1
    simp only [eq_intCast, Int.cast_natCast, Int.cast_one] at h
    rw [Nat.cast_succ, Nat.cast_succ, DeltaRing.delta_add, DeltaRing.delta_add, ih,
      DeltaRing.delta_one, DeltaRing.delta_one, ← h]
    push_cast
    ring

/-- In a `δ`-ring, `δ p = 1 - p ^ (p - 1)`. -/
public theorem delta_natCast_self (p : ℕ) [hp : Fact p.Prime] (A : Type u) [CommRing A]
    [DeltaRing p A] : DeltaRing.delta p (p : A) = 1 - (p : A) ^ (p - 1) := by
  rw [delta_natCast, DeltaRing.delta_int]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : ((p : ℤ) - (p : ℤ) ^ p) / p = 1 - (p : ℤ) ^ (p - 1) := by
    rw [show (p : ℤ) - (p : ℤ) ^ p = p * (1 - (p : ℤ) ^ (p - 1)) by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]]
    exact Int.mul_ediv_cancel_left _ hp0
  rw [e]
  push_cast
  ring

/-- The Frobenius lift of a `δ`-ring commutes with `δ`. -/
public theorem delta_frobenius (p : ℕ) [hp : Fact p.Prime] (A : Type u) [CommRing A]
    [DeltaRing p A] (x : A) : DeltaRing.delta p (DeltaRing.frobenius p A x) =
      DeltaRing.frobenius p A (DeltaRing.delta p x) := by
  have hE := congrArg (aeval (R := ℤ) ![x, DeltaRing.delta p x]) (deltaPowPoly_identity p)
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_zero, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, DeltaRing.map_addCorrection] at hE
  rw [← delta_pow] at hE
  have hpp : (p : A) * (p : A) ^ (p - 1) = (p : A) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, DeltaRing.delta_add,
    DeltaRing.delta_mul (p : A) (DeltaRing.delta p x), delta_natCast_self]
  linear_combination hE - (DeltaRing.delta p (DeltaRing.delta p x)) * hpp

end DirectSummandAux.Internal

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ManinSequence
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree
import MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Manin's elementary proof in characteristic two

This file packages the ordinary and supersingular normal-form cases, following
Chahal--Soomro--Top, *Rocky Mountain J. Math.* 44 (2014).
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

noncomputable section

open Polynomial
open scoped CharTwo
open MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

universe u

variable {F : Type u} [Field F]

private lemma intDegree_add_eq_left_of_lt {x y : RatFunc F}
    (hx0 : x ≠ 0) (hdegree : y.intDegree < x.intDegree) :
    (x + y).intDegree = x.intDegree := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hsum0 : x + y ≠ 0 := by
    intro hzero
    have hxy : x = -y := by linear_combination hzero
    have hdegrees := congrArg RatFunc.intDegree hxy
    rw [RatFunc.intDegree_neg] at hdegrees
    omega
  apply le_antisymm
  · exact (RatFunc.intDegree_add_le hsum0).trans
      (max_le le_rfl hdegree.le)
  · have hrecover : (x + y) + -y = x := by ring
    have hrecover0 : (x + y) + -y ≠ 0 := by rw [hrecover]; exact hx0
    have hbound := RatFunc.intDegree_add_le hrecover0
    rw [hrecover, RatFunc.intDegree_neg] at hbound
    by_contra hnot
    have hlt : (x + y).intDegree < x.intDegree := lt_of_not_ge hnot
    omega

private def quadraticDegree (q : ℕ) (a n : ℤ) : ℤ :=
  n ^ 2 + a * n + q

private def nonnegativeQuadraticDegreeData (q N : ℕ) (a : ℤ)
    (ha : a = (q : ℤ) + 1 - (N : ℤ))
    (hnonneg : ∀ n, 0 ≤ quadraticDegree q a n)
    (hnoAdjacent : ∀ n, quadraticDegree q a n = 0 →
      quadraticDegree q a (n + 1) = 0 → False) :
    MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N :=
  MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData.ofQuadratic q N a ha
    (by simpa only [quadraticDegree] using hnonneg)
    (by simpa only [quadraticDegree] using hnoAdjacent)

private def positiveQuadraticDegreeData (q N : ℕ) (a : ℤ)
    (ha : a = (q : ℤ) + 1 - (N : ℤ)) (hpos : ∀ n, 0 < quadraticDegree q a n) :
    MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N :=
  nonnegativeQuadraticDegreeData q N a ha (fun n ↦ (hpos n).le)
    (fun n hn _ ↦ by nlinarith [hpos n])

private lemma degreeDataAtTwo_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 5) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 2 N) := by
  have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨positiveQuadraticDegreeData 2 1 2 (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (n + 1)])⟩
  · exact ⟨positiveQuadraticDegreeData 2 2 1 (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (2 * n + 1)])⟩
  · exact ⟨positiveQuadraticDegreeData 2 3 0 (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg n])⟩
  · exact ⟨positiveQuadraticDegreeData 2 4 (-1) (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (2 * n - 1)])⟩
  · exact ⟨positiveQuadraticDegreeData 2 5 (-2) (by norm_num) (by
      intro n
      norm_num [quadraticDegree]
      nlinarith [sq_nonneg (n - 1)])⟩

private lemma degreeDataAtFour_of_pointCount_bounds (N : ℕ) (hpos : 1 ≤ N) (hle : N ≤ 9) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData 4 N) := by
  let a : ℤ := 5 - N
  have hNpos : (1 : ℤ) ≤ N := by exact_mod_cast hpos
  have hNle : (N : ℤ) ≤ 9 := by exact_mod_cast hle
  have hdisc : a ^ 2 ≤ 16 := by
    dsimp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNpos) (sub_nonneg.mpr hNle)]
  refine ⟨nonnegativeQuadraticDegreeData 4 N a (by simp [a]) ?_ ?_⟩
  · intro n
    norm_num [quadraticDegree]
    nlinarith [sq_nonneg (2 * n + a)]
  · intro n hn hn1
    norm_num [quadraticDegree] at hn hn1
    nlinarith [sq_nonneg (2 * n + a)]

/-- **Manin degree data over the field with two elements.** Let $F$ be a field with exactly
two elements, let $W$ be any Weierstrass curve over $F$, and let $N$ be the number of
nonsingular points of $W$ over $F$, including the point at infinity. Then there is Manin degree
data for $(2, N)$: a function $d : \mathbb{Z} \to \mathbb{N}$ with $d(0) = 2$, $d(-1) = N$,
$d(n - 1) + d(n + 1) = 2 d(n) + 2$ for every integer $n$, and no integer $n$ with
$d(n) = d(n + 1) = 0$.

The proof needs only the elementary bounds $1 \le N \le 2 \cdot 2 + 1$; the point at infinity
gives the lower bound. -/
theorem manin_degree_data_of_card_eq_two [Finite F] (hF : Nat.card F = 2)
    (W : WeierstrassCurve F) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using degreeDataAtTwo_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)

/-- **Manin degree data over the field with four elements.** Let $F$ be a field with exactly
four elements, let $W$ be any Weierstrass curve over $F$, and let $N$ be the number of
nonsingular points of $W$ over $F$, including the point at infinity. Then there is Manin degree
data for $(4, N)$: a function $d : \mathbb{Z} \to \mathbb{N}$ with $d(0) = 4$, $d(-1) = N$,
$d(n - 1) + d(n + 1) = 2 d(n) + 2$ for every integer $n$, and no integer $n$ with
$d(n) = d(n + 1) = 0$.

The proof needs only the elementary bounds $1 \le N \le 2 \cdot 4 + 1$; the point at infinity
gives the lower bound. -/
theorem manin_degree_data_of_card_eq_four [Finite F] (hF : Nat.card F = 4)
    (W : WeierstrassCurve F) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  simpa only [hF] using degreeDataAtFour_of_pointCount_bounds
    (Nat.card W.toAffine.Point) Nat.card_pos (by omega)

private def frobeniusTail (h k : F[X]) : ℕ → F[X]
  | 0 => 0
  | e + 1 => frobeniusTail h k e ^ 2 + k ^ (2 ^ (e + 1) - 2) * h

private lemma frobeniusTail_identity [CharP F 2] (h k : F[X]) (e : ℕ) :
    frobeniusTail h k e ^ 2 + k ^ (2 ^ e) * frobeniusTail h k e =
      h ^ (2 ^ e) + k ^ (2 * (2 ^ e - 1)) * h := by
  induction e with
  | zero => simp [frobeniusTail, CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hsq := congrArg (fun p : F[X] ↦ p ^ 2) ih
      rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow, mul_pow] at hsq
      have hB4 : (frobeniusTail h k e ^ 2) ^ 2 = frobeniusTail h k e ^ 4 := by
        ring
      have hk2q : (k ^ (2 ^ e)) ^ 2 = k ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hh2q : (h ^ (2 ^ e)) ^ 2 = h ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
      have hk4q : (k ^ (2 * (2 ^ e - 1))) ^ 2 = k ^ (4 * q - 4) := by
        rw [← pow_mul]
        congr 1
        dsimp [q]
        omega
      rw [hB4, hk2q, hh2q, hk4q] at hsq
      have hsq' :
          frobeniusTail h k e ^ 4 + k ^ (2 * q) * frobeniusTail h k e ^ 2 =
            h ^ (2 * q) + k ^ (4 * q - 4) * h ^ 2 := hsq
      rw [frobeniusTail, hq, CharTwo.add_sq]
      rw [show (k ^ (2 * q - 2) * h) ^ 2 =
        k ^ (4 * q - 4) * h ^ 2 by
          rw [mul_pow, ← pow_mul]
          congr 2
          omega]
      rw [mul_add]
      rw [show k ^ (2 * q) * (k ^ (2 * q - 2) * h) =
        k ^ (4 * q - 2) * h by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega]
      rw [show h ^ (2 * q) = (h ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show k ^ (2 * (2 * q - 1)) = k ^ (4 * q - 2) by
        congr 1
        omega]
      have hcancel :
          k ^ (4 * q - 4) * h ^ 2 + k ^ (4 * q - 4) * h ^ 2 = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination hsq' + hcancel

/-- Over a field of characteristic two, for polynomials `h, k` and an exponent `e > 0`, the
derivative of the Frobenius tail of `h` and `k` at `e` is `k ^ (2 ^ e - 2)` times the derivative
of `h`. -/
private lemma derivative_frobeniusTail [CharP F 2] (h k : F[X]) {e : ℕ} (he : 0 < e) :
    (frobeniusTail h k e).derivative = k ^ (2 ^ e - 2) * h.derivative := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hsq (p : F[X]) : (p ^ 2).derivative = 0 := by
    rw [derivative_sq, CharTwo.two_eq_zero, map_zero, zero_mul, zero_mul]
  rw [frobeniusTail, show 2 ^ (e + 1) - 2 = (2 ^ e - 1) * 2 by rw [pow_succ]; omega, pow_mul,
    derivative_add, derivative_mul, hsq, hsq, zero_mul, zero_add, zero_add]

/-- If the polynomial `h` has degree three, the polynomial `k` has degree at most one and `e > 0`,
then the Frobenius tail of `h` and `k` at `e` has degree `3 * 2 ^ (e - 1)`. -/
private lemma frobeniusTail_natDegree {h k : F[X]} (hh : h.natDegree = 3)
    (hk : k.natDegree ≤ 1) (e : ℕ) (he : 0 < e) :
    (frobeniusTail h k e).natDegree = 3 * 2 ^ (e - 1) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusTail, hh]
  | more e ih ih1 =>
      have hsq : (frobeniusTail h k (e + 1) ^ 2).natDegree = 6 * 2 ^ e := by
        rw [natDegree_pow, ih1 (by omega), Nat.add_sub_cancel]
        ring
      have hpow : 2 ^ (e + 1 + 1) = 4 * 2 ^ e := by ring
      have hpos : 0 < 2 ^ e := pow_pos (by norm_num) e
      have hlast : (k ^ (2 ^ (e + 1 + 1) - 2) * h).natDegree ≤
          (2 ^ (e + 1 + 1) - 2) * 1 + 3 :=
        natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hk) hh.le
      rw [frobeniusTail, natDegree_add_eq_left_of_natDegree_lt (by omega), hsq,
        show e + 2 - 1 = e + 1 by omega, pow_succ]
      ring

/-- Every element `x` of a finite field `F` satisfies `x ^ q = x`, where `q` is the number of
elements of `F`. -/
private lemma pow_natCard [Finite F] (x : F) : x ^ Nat.card F = x := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- Every nonzero element `x` of a finite field `F` satisfies `x ^ (q - 1) = 1`, where `q` is the
number of elements of `F`. -/
private lemma pow_natCard_sub_one [Finite F] {x : F} (hx : x ≠ 0) :
    x ^ (Nat.card F - 1) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one x hx]

private def charTwoExponent [Finite F] : ℕ := Nat.log 2 (Nat.card F)

private lemma card_eq_two_pow [Finite F] [CharP F 2] :
    Nat.card F = 2 ^ charTwoExponent (F := F) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  obtain ⟨e, _, he⟩ := @FiniteField.card F _ fintypeF 2 _
  unfold charTwoExponent
  rw [@Nat.card_eq_fintype_card F fintypeF, he, Nat.log_pow (by norm_num)]

private lemma charTwoExponent_pos [Finite F] [CharP F 2] :
    0 < charTwoExponent (F := F) := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  rw [card_eq_two_pow (F := F)] at hcard
  exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard

private def charTwoFiber (b c : F) :=
  {y : F // y ^ 2 + b * y = c}

private instance charTwoFiberFinite [Finite F] (b c : F) :
    Finite (charTwoFiber b c) := by
  unfold charTwoFiber
  infer_instance

private lemma charTwoFiber_card_eq_one [Finite F] [CharP F 2] (c : F) :
    Nat.card (charTwoFiber 0 c) = 1 := by
  have hsquareInjective : Function.Injective (fun y : F ↦ y ^ 2) := by
    intro y z hyz
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hyz) with hyz | hyz
    · exact hyz
    · simpa only [CharTwo.neg_eq] using hyz
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hsquareInjective c
  let _ : Nonempty (charTwoFiber 0 c) := ⟨⟨r, by simpa using hr⟩⟩
  let _ : Subsingleton (charTwoFiber 0 c) := ⟨by
    intro y z
    apply Subtype.ext
    apply hsquareInjective
    simpa using y.property.trans z.property.symm⟩
  exact Nat.card_unique

private lemma charTwoFiber_card_eq_two [CharP F 2]
    {b c r : F} (hb : b ≠ 0) (hr : r ^ 2 + b * r = c) :
    Nat.card (charTwoFiber b c) = 2 := by
  classical
  have htwo : (2 : F) = 0 := CharTwo.two_eq_zero
  have hrb : (r + b) ^ 2 + b * (r + b) = c := by
    linear_combination hr + (r * b + b ^ 2) * htwo
  have hbr : r + b ≠ r := by
    intro h
    apply hb
    linear_combination h
  let e : charTwoFiber b c ≃ Bool :=
    { toFun := fun y ↦ if y.1 = r then true else false
      invFun := fun value ↦ match value with
        | true => ⟨r, hr⟩
        | false => ⟨r + b, hrb⟩
      left_inv := by
        intro y
        have hfactor : (y.1 + r) * (y.1 + r + b) = 0 := by
          linear_combination y.property + hr + (y.1 * r + c) * htwo
        have hy : y.1 = r ∨ y.1 = r + b := by
          rcases mul_eq_zero.mp hfactor with h | h
          · left
            simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
          · right
            have hyr : y.1 + r = b := by
              simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
            calc
              y.1 = (y.1 + r) + r := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = b + r := by rw [hyr]
              _ = r + b := add_comm _ _
        apply Subtype.ext
        rcases hy with hy | hy
        · simp [hy]
        · simp [hy, hbr]
      right_inv := by
        intro value
        cases value <;> simp [hbr] }
  simpa using Nat.card_congr e

private lemma charTwoFiber_card_eq_zero (b c : F)
    (hempty : ¬∃ y, y ^ 2 + b * y = c) :
    Nat.card (charTwoFiber b c) = 0 := by
  let _ : IsEmpty (charTwoFiber b c) := ⟨fun y ↦ hempty ⟨y.1, y.property⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private lemma charTwoFiber_card_le_two [Finite F] [CharP F 2]
    (b c : F) : Nat.card (charTwoFiber b c) ≤ 2 := by
  by_cases hb : b = 0
  · subst b
    rw [charTwoFiber_card_eq_one]
    omega
  by_cases hexists : ∃ y, y ^ 2 + b * y = c
  · obtain ⟨r, hr⟩ := hexists
    rw [charTwoFiber_card_eq_two hb hr]
  · rw [charTwoFiber_card_eq_zero b c hexists]
    omega

private def frobeniusValue (c b : F) : ℕ → F
  | 0 => 0
  | e + 1 => frobeniusValue c b e ^ 2 + b ^ (2 ^ (e + 1) - 2) * c

private lemma eval_frobeniusTail (h k : F[X]) (x : F) (e : ℕ) :
    (frobeniusTail h k e).eval x =
      frobeniusValue (h.eval x) (k.eval x) e := by
  induction e with
  | zero => simp [frobeniusTail, frobeniusValue]
  | succ e ih => simp [frobeniusTail, frobeniusValue, ih]

private lemma frobeniusValue_eq_zero_or_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0) :
    frobeniusValue c b (charTwoExponent (F := F)) = 0 ∨
      frobeniusValue c b (charTwoExponent (F := F)) = b := by
  have htail := congrArg (Polynomial.eval (0 : F))
    (frobeniusTail_identity (C c) (C b) (charTwoExponent (F := F)))
  simp only [eval_add, eval_mul, eval_pow, eval_C] at htail
  rw [eval_frobeniusTail, eval_C, eval_C,
    ← card_eq_two_pow (F := F), pow_natCard, pow_natCard] at htail
  rw [show b ^ (2 * (Nat.card F - 1)) = 1 by
    rw [mul_comm, pow_mul, pow_natCard_sub_one hb, one_pow], one_mul] at htail
  rw [CharTwo.add_self_eq_zero] at htail
  have hfactor :
      frobeniusValue c b (charTwoExponent (F := F)) *
        (frobeniusValue c b (charTwoExponent (F := F)) + b) = 0 := by
    calc
      _ = frobeniusValue c b (charTwoExponent (F := F)) ^ 2 +
          b * frobeniusValue c b (charTwoExponent (F := F)) := by ring
      _ = 0 := htail
  rcases mul_eq_zero.mp hfactor with hzero | heq
  · exact Or.inl hzero
  · exact Or.inr (by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left heq)

private def charTwoQuadratic (b c : F) : F[X] :=
  X ^ 2 + C b * X + C c

private def frobeniusQuotient (b c : F) : ℕ → F[X]
  | 0 => 0
  | e + 1 =>
      charTwoQuadratic b c * frobeniusQuotient b c e ^ 2 +
        C (b ^ (2 ^ (e + 1) - 2))

private lemma frobenius_polynomial_mod_quadratic [CharP F 2]
    (b c : F) (e : ℕ) :
    X ^ (2 ^ e) + C (b ^ (2 ^ e - 1)) * X + C (frobeniusValue c b e) =
      charTwoQuadratic b c * frobeniusQuotient b c e := by
  induction e with
  | zero => simp [frobeniusValue, frobeniusQuotient,
      CharTwo.add_self_eq_zero]
  | succ e ih =>
      let q := 2 ^ e
      have hq : 2 ^ (e + 1) = 2 * q := by simp [q, pow_succ, mul_comm]
      have hqpos : 0 < q := by simp [q]
      have hbpow : (b ^ (q - 1)) ^ 2 = b ^ (2 * q - 2) := by
        rw [← pow_mul]
        congr 1
        omega
      have hbnext : b ^ (2 * q - 2) * b = b ^ (2 * q - 1) := by
        calc
          b ^ (2 * q - 2) * b = b ^ (2 * q - 2 + 1) := (pow_succ _ _).symm
          _ = b ^ (2 * q - 1) := by congr 1; omega
      rw [frobeniusValue, frobeniusQuotient, hq]
      rw [show X ^ (2 * q) = (X ^ q) ^ 2 by
        rw [← pow_mul]
        congr 1
        omega]
      rw [show C (b ^ (2 * q - 1)) * X =
        C (b ^ (2 * q - 2)) * (C b * X) by
          calc
            C (b ^ (2 * q - 1)) * X =
                C (b ^ (2 * q - 2) * b) * X := by rw [hbnext]
            _ = (C (b ^ (2 * q - 2)) * C b) * X := by rw [map_mul]
            _ = C (b ^ (2 * q - 2)) * (C b * X) := by ring]
      rw [show C (frobeniusValue c b e ^ 2 + b ^ (2 * q - 2) * c) =
        C (frobeniusValue c b e) ^ 2 +
          C (b ^ (2 * q - 2)) * C c by simp]
      rw [show C (b ^ (2 * q - 2)) = C (b ^ (q - 1)) ^ 2 by
        rw [← map_pow, hbpow]]
      calc
        (X ^ q) ^ 2 + C (b ^ (q - 1)) ^ 2 * (C b * X) +
              (C (frobeniusValue c b e) ^ 2 +
                C (b ^ (q - 1)) ^ 2 * C c) =
            (X ^ q + C (b ^ (q - 1)) * X +
              C (frobeniusValue c b e)) ^ 2 +
                C (b ^ (q - 1)) ^ 2 * charTwoQuadratic b c := by
          rw [CharTwo.add_sq, CharTwo.add_sq]
          unfold charTwoQuadratic
          have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
          linear_combination
            -(X ^ 2 * C (b ^ (q - 1)) ^ 2) * htwo
        _ = (charTwoQuadratic b c * frobeniusQuotient b c e) ^ 2 +
              C (b ^ (q - 1)) ^ 2 * charTwoQuadratic b c := by
          rw [show X ^ q + C (b ^ (q - 1)) * X +
            C (frobeniusValue c b e) =
              charTwoQuadratic b c * frobeniusQuotient b c e by
                simpa only [q] using ih]
        _ = charTwoQuadratic b c *
              (charTwoQuadratic b c * frobeniusQuotient b c e ^ 2 +
                C (b ^ (q - 1)) ^ 2) := by ring

private lemma frobeniusValue_eq_zero_of_mem_fiber [Finite F] [CharP F 2]
    {b c y : F} (hb : b ≠ 0) (hy : y ^ 2 + b * y = c) :
    frobeniusValue c b (charTwoExponent (F := F)) = 0 := by
  have h := congrArg (eval y) (frobenius_polynomial_mod_quadratic b c (charTwoExponent (F := F)))
  simp only [charTwoQuadratic, eval_add, eval_mul, eval_pow, eval_X, eval_C, hy,
    ← card_eq_two_pow (F := F), pow_natCard, pow_natCard_sub_one hb, one_mul,
    CharTwo.add_self_eq_zero, zero_mul, zero_add] at h
  exact h

private def charTwoFrobeniusPolynomial [Finite F] : F[X] :=
  X ^ Nat.card F - X

private lemma charTwoFrobeniusPolynomial_ne_zero [Finite F] :
    (charTwoFrobeniusPolynomial : F[X]) ≠ 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hdegree := Polynomial.natDegree_X_pow_sub_X (R := F)
    (@Fintype.one_lt_card F fintypeF _)
  intro hzero
  unfold charTwoFrobeniusPolynomial at hzero
  rw [@Nat.card_eq_fintype_card F fintypeF] at hzero
  rw [hzero] at hdegree
  simp only [natDegree_zero] at hdegree
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega

private lemma charTwoFrobeniusPolynomial_splits [Finite F] :
    (charTwoFrobeniusPolynomial : F[X]).Splits := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [Polynomial.splits_iff_card_roots]
  unfold charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X,
    Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
  simp

private lemma exists_mem_charTwoFiber_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    ∃ y, y ^ 2 + b * y = c := by
  have hmod := frobenius_polynomial_mod_quadratic b c
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F), pow_natCard_sub_one hb, hvalue] at hmod
  simp only [map_one, one_mul, map_zero, add_zero] at hmod
  have hmod' :
      charTwoFrobeniusPolynomial =
        charTwoQuadratic b c *
          frobeniusQuotient b c (charTwoExponent (F := F)) := by
    unfold charTwoFrobeniusPolynomial
    simpa only [sub_eq_add_neg, CharTwo.neg_eq] using hmod
  have hdiv : charTwoQuadratic b c ∣
      (charTwoFrobeniusPolynomial : F[X]) :=
    ⟨frobeniusQuotient b c (charTwoExponent (F := F)), hmod'⟩
  have hsplit : (charTwoQuadratic b c).Splits :=
    charTwoFrobeniusPolynomial_splits.of_dvd
      charTwoFrobeniusPolynomial_ne_zero hdiv
  have hnatDegree : (charTwoQuadratic b c).natDegree = 2 := by
    exact (Polynomial.isMonicOfDegree_add_add_two b c).natDegree_eq
  have hdegree : (charTwoQuadratic b c).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [hnatDegree]
    norm_num
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdegree
  refine ⟨y, ?_⟩
  unfold charTwoQuadratic at hy
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  have hy' : y ^ 2 + b * y = -c := eq_neg_of_add_eq_zero_left hy
  simpa only [CharTwo.neg_eq] using hy'

private lemma charTwoFiber_card_eq_two_of_value_eq_zero [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = 0) :
    Nat.card (charTwoFiber b c) = 2 := by
  obtain ⟨y, hy⟩ := exists_mem_charTwoFiber_of_value_eq_zero hb hvalue
  exact charTwoFiber_card_eq_two hb hy

private lemma charTwoFiber_card_eq_zero_of_value_eq [Finite F] [CharP F 2]
    {b c : F} (hb : b ≠ 0)
    (hvalue : frobeniusValue c b (charTwoExponent (F := F)) = b) :
    Nat.card (charTwoFiber b c) = 0 := by
  apply charTwoFiber_card_eq_zero
  rintro ⟨y, hy⟩
  have hzero := frobeniusValue_eq_zero_of_mem_fiber hb hy
  exact hb (hvalue ▸ hzero)

private def ordinaryH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₆

private def ordinaryU [Finite F] (W : WeierstrassCurve F) : F[X] :=
  X * frobeniusTail (ordinaryH W) X (charTwoExponent (F := F))

private lemma ordinaryH_pow_card [Finite F] (W : WeierstrassCurve F) :
    ordinaryH W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₂ * X ^ (2 * Nat.card F) + C W.a₆ := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  rw [← @FiniteField.Polynomial.expand_card F _ fintypeF]
  simp only [ordinaryH, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring

private lemma ordinaryU_identity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryU W ^ 2 + X ^ (Nat.card F + 1) * ordinaryU W =
      X ^ 2 * ordinaryH W ^ Nat.card F + X ^ (2 * Nat.card F) * ordinaryH W := by
  have htail := frobeniusTail_identity (ordinaryH W) X
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F)] at htail
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  have hterm :
      X ^ 2 * (X ^ (2 * (Nat.card F - 1)) * ordinaryH W) =
        X ^ (2 * Nat.card F) * ordinaryH W := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  unfold ordinaryU
  calc
    (X * frobeniusTail (ordinaryH W) X charTwoExponent) ^ 2 +
        X ^ (Nat.card F + 1) *
          (X * frobeniusTail (ordinaryH W) X charTwoExponent) =
      X ^ 2 * (frobeniusTail (ordinaryH W) X charTwoExponent ^ 2 +
        X ^ Nat.card F * frobeniusTail (ordinaryH W) X charTwoExponent) := by
          ring
    _ = X ^ 2 * (ordinaryH W ^ Nat.card F +
        X ^ (2 * (Nat.card F - 1)) * ordinaryH W) := by rw [htail]
    _ = _ := by rw [mul_add, hterm]

private def ordinaryTwist (W : WeierstrassCurve F) :
    WeierstrassCurve (RatFunc F) :=
  ⟨RatFunc.X, RatFunc.X ^ 3 + RatFunc.C W.a₆, 0, 0,
    RatFunc.C W.a₆ * RatFunc.X ^ 6⟩

private lemma ordinary_a₆_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    W.a₆ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  exact h

private lemma ordinaryTwist_discriminant [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryTwist W).Δ = RatFunc.C W.a₆ * RatFunc.X ^ 12 := by
  simp only [ordinaryTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, zero_add, sub_zero, CharTwo.neg_eq]
  ring_nf

private instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (ordinaryTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ordinaryTwist_discriminant,
    isUnit_iff_ne_zero]
  exact mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr (ordinary_a₆_ne_zero W))
    (pow_ne_zero 12 RatFunc.X_ne_zero)

private lemma ordinaryQ_equation [CharP F 2] (W : WeierstrassCurve F) :
    (ordinaryTwist W).toAffine.Equation (RatFunc.X ^ 3) 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [ordinaryTwist]
  ring_nf
  rw [CharTwo.two_eq_zero]
  simp

private def ordinaryQ [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (ordinaryTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (ordinaryQ_equation W)

private def ordinaryPZeroX [Finite F] : RatFunc F :=
  RatFunc.X ^ (Nat.card F + 2)

private def ordinaryPZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (X ^ 2 * ordinaryU W)

private lemma ordinary_pZero_polynomial_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (X ^ 2 * ordinaryU W) ^ 2 +
        X * X ^ (Nat.card F + 2) * (X ^ 2 * ordinaryU W) =
      (X ^ (Nat.card F + 2)) ^ 3 +
        (X ^ 3 + C W.a₆) * (X ^ (Nat.card F + 2)) ^ 2 +
        C W.a₆ * X ^ 6 := by
  have hu := ordinaryU_identity W
  have hh := ordinaryH_pow_card W
  rw [hh] at hu
  unfold ordinaryH at hu
  have hcancel :
      C W.a₂ * X ^ (2 * Nat.card F + 6) +
        C W.a₂ * X ^ (2 * Nat.card F + 6) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination X ^ 4 * hu + hcancel

private lemma ordinaryPZero_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryTwist W).toAffine.Equation (ordinaryPZeroX (F := F))
      (ordinaryPZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (algebraMap F[X] (RatFunc F))
    (ordinary_pZero_polynomial_equation W)
  simpa only [ordinaryTwist, ordinaryPZeroX, ordinaryPZeroY, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, add_zero] using h

private def ordinaryPZero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryTwist W).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (ordinaryPZero_equation W)

private local instance : DecidableEq F := Classical.decEq F

/-- Let `E` be a Weierstrass curve over a field `K` with decidable equality, and let `(x₁, y₁)`
and `(x₂, y₂)` be nonsingular points of `E` with `x₁ ≠ x₂`. Then `(x₁, y₁) - (x₂, y₂)` is the
affine point whose first coordinate comes from the chord through `-(x₁, y₁)` and `(x₂, y₂)`. -/
private lemma some_sub_some_of_X_ne {K : Type*} [Field K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {x₁ y₁ x₂ y₂ : K} (h₁ : E.Nonsingular x₁ y₁)
    (h₂ : E.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ y h, (.some x₁ y₁ h₁ - .some x₂ y₂ h₂ : E.Point) =
      .some (E.addX x₁ x₂ (E.slope x₁ x₂ (E.negY x₁ y₁) y₂)) y h := by
  rw [show (.some x₁ y₁ h₁ - .some x₂ y₂ h₂ : E.Point) =
    -(-.some x₁ y₁ h₁ + .some x₂ y₂ h₂) by abel, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx, WeierstrassCurve.Affine.Point.neg_some]
  exact ⟨_, _, rfl⟩

/-- Let `P, Q` be elements of an additive commutative group `A` and let `D : A → ℕ` be an even
function with `D 0 = 0`, `D Q = 1` and `D (Q + Q) = 4`. Suppose that `D (P + n • Q) ≠ 0` for every
integer `n` with `P + n • Q ≠ 0`, and that
`D (P + (n - 1) • Q) + D (P + (n + 1) • Q) = 2 * D (P + n • Q) + 2` for every integer `n` for which
`P + n • Q`, `P + (n - 1) • Q` and `P + (n + 1) • Q` are all nonzero. If `D P = q` and
`D (P - Q) = N`, then there is Manin degree data for `q` and `N`. -/
private lemma degreeData_of_translates {A : Type*} [AddCommGroup A] {D : A → ℕ} {P Q : A}
    {q N : ℕ} (hzero : D 0 = 0) (hneg : ∀ R, D (-R) = D R) (hQ : D Q = 1) (htwo : D (Q + Q) = 4)
    (hne : ∀ n : ℤ, P + n • Q ≠ 0 → D (P + n • Q) ≠ 0)
    (hrec : ∀ n : ℤ, P + n • Q ≠ 0 → P + (n - 1) • Q ≠ 0 → P + (n + 1) • Q ≠ 0 →
      D (P + (n - 1) • Q) + D (P + (n + 1) • Q) = 2 * D (P + n • Q) + 2)
    (hP : D P = q) (hPQ : D (P - Q) = N) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N) := by
  have hadd (n : ℤ) : P + (n + 1) • Q = P + n • Q + Q := by rw [add_one_zsmul, add_assoc]
  have hsub (n : ℤ) : P + (n - 1) • Q = P + n • Q - Q := by rw [sub_one_zsmul]; abel
  refine ⟨{
    d := fun n ↦ D (P + n • Q)
    zero := by simpa using hP
    negOne := by simpa [← sub_eq_add_neg] using hPQ
    recurrence := fun n ↦ ?_
    noAdjacentZeros := fun n hn hn1 ↦ ?_ }⟩
  · by_cases h0 : P + n • Q = 0
    · rw [hadd, hsub, h0, zero_add, zero_sub, hneg, hQ, hzero]
    by_cases hm : P + (n - 1) • Q = 0
    · rw [hm, hadd, sub_eq_zero.mp ((hsub n).symm.trans hm), hzero, htwo, hQ]
    by_cases hp : P + (n + 1) • Q = 0
    · rw [hp, hsub, eq_neg_of_add_eq_zero_left ((hadd n).symm.trans hp), ← neg_add', hneg, hneg,
        hzero, htwo, hQ]
    exact hrec n h0 hm hp
  · have h0 := of_not_not (mt (hne n) (not_not.mpr hn))
    have h1 := of_not_not (mt (hne (n + 1)) (not_not.mpr hn1))
    rw [hadd, h0, zero_add] at h1
    simp [h1, hzero] at hQ

/-- Zero at the point at infinity, and the degree of the reduced numerator of `φ x` at an affine
point `(x, y)`. -/
private def coordinateHeight (E : WeierstrassCurve.Affine (RatFunc F))
    (φ : RatFunc F → RatFunc F) : E.Point → ℕ
  | 0 => 0
  | .some x _ _ => (φ x).num.natDegree

/-- Let `E` be a Weierstrass curve over `F(X)`, let `φ : F(X) → F(X)` be a function, and let
`P = (xP, yP)` and `Q = (xQ, yQ)` be nonsingular points of `E` with `xP ≠ xQ` and `yQ` different
from the second coordinate of `-Q`. Write `h x` for the degree of the reduced numerator of `φ x`.
Suppose that `h` is one at `Q` and four at `Q + Q`, that for every affine point `P + n • Q` with
first coordinate `x` the reduced denominator of `φ x` has degree less than `h x`, and that, for
every nonsingular point `R` of `E` with first coordinate different from `xQ`, if this inequality
holds at `R`, `R - Q` and `R + Q`, then `h (R - Q) + h (R + Q) = 2 * h R + 2`. The first coordinates
of `Q + Q`, `R - Q`, `R + Q` and `P - Q` are those given by the addition formulas. If `h` is `q` at
`P` and `N` at `P - Q`, then there is Manin degree data for `q` and `N`. -/
private lemma degreeData_of_twist {E : WeierstrassCurve.Affine (RatFunc F)}
    (φ : RatFunc F → RatFunc F) {xP yP xQ yQ : RatFunc F} (hP : E.Nonsingular xP yP)
    (hQ : E.Nonsingular xQ yQ) {q N : ℕ} (hx : xP ≠ xQ) (hy : yQ ≠ E.negY xQ yQ)
    (hone : (φ xQ).num.natDegree = 1)
    (hfour : (φ (E.addX xQ xQ (E.slope xQ xQ yQ yQ))).num.natDegree = 4)
    (hdegree : ∀ (n : ℤ) {x y h}, .some xP yP hP + n • .some xQ yQ hQ = (.some x y h : E.Point) →
      (φ x).denom.natDegree < (φ x).num.natDegree)
    (hidentity : ∀ {x y}, E.Nonsingular x y → x ≠ xQ →
      (φ x).denom.natDegree < (φ x).num.natDegree →
      (φ (E.addX x xQ (E.slope x xQ (E.negY x y) yQ))).denom.natDegree <
        (φ (E.addX x xQ (E.slope x xQ (E.negY x y) yQ))).num.natDegree →
      (φ (E.addX x xQ (E.slope x xQ y yQ))).denom.natDegree <
        (φ (E.addX x xQ (E.slope x xQ y yQ))).num.natDegree →
      (φ (E.addX x xQ (E.slope x xQ (E.negY x y) yQ))).num.natDegree +
        (φ (E.addX x xQ (E.slope x xQ y yQ))).num.natDegree = 2 * (φ x).num.natDegree + 2)
    (hzero : (φ xP).num.natDegree = q)
    (hminus : (φ (E.addX xP xQ (E.slope xP xQ (E.negY xP yP) yQ))).num.natDegree = N) :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData q N) := by
  refine degreeData_of_translates (D := coordinateHeight E φ) (P := .some xP yP hP)
    (Q := .some xQ yQ hQ) rfl (fun R ↦ by cases R <;> rfl) hone ?_ (fun n hn ↦ ?_)
    (fun n hn hm hp ↦ ?_) hzero ?_
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    exact hfour
  · cases hR : (.some xP yP hP + n • .some xQ yQ hQ : E.Point) with
    | zero => exact (hn hR).elim
    | some x y h => exact (Nat.zero_le _).trans_lt (hdegree n hR) |>.ne'
  · have hdegreeMinus := @hdegree (n - 1)
    have hdegreePlus := @hdegree (n + 1)
    rw [sub_one_zsmul, ← add_assoc, ← sub_eq_add_neg] at hm hdegreeMinus ⊢
    rw [add_one_zsmul, ← add_assoc] at hp hdegreePlus ⊢
    cases hR : (.some xP yP hP + n • .some xQ yQ hQ : E.Point) with
    | zero => exact (hn hR).elim
    | some x y h =>
        rw [hR] at hm hp hdegreeMinus hdegreePlus
        have hxQ : x ≠ xQ := fun hxQ ↦
          (WeierstrassCurve.Affine.Point.X_eq_iff.mp hxQ).elim (fun heq ↦ hm (sub_eq_zero.mpr heq))
            fun heq ↦ hp (eq_neg_iff_add_eq_zero.mp heq)
        obtain ⟨y', h', hsub⟩ := some_sub_some_of_X_ne h hQ hxQ
        have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne hxQ (h₁ := h) (h₂ := hQ)
        rw [hsub, hadd]
        exact hidentity h hxQ (hdegree n hR) (hdegreeMinus hsub) (hdegreePlus hadd)
  · obtain ⟨y, h, hsub⟩ := some_sub_some_of_X_ne hP hQ hx
    rw [hsub]
    exact hminus

/-- The reduced numerator of the rational function `X ^ n` has degree `n`. -/
private lemma num_natDegree_X_pow (n : ℕ) : (RatFunc.X ^ n : RatFunc F).num.natDegree = n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap, natDegree_X_pow]

private def ordinaryPoint [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    (ordinaryTwist W).toAffine.Point := ordinaryPZero W + n • ordinaryQ W

private lemma ordinaryPoint_add_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ordinaryPoint W (n + 1) = ordinaryPoint W n + ordinaryQ W := by
  rw [ordinaryPoint, ordinaryPoint, add_one_zsmul]
  abel

private def ordinaryPaperX (x : RatFunc F) : RatFunc F := x / RatFunc.X ^ 2

private def ordinaryPaperY (y : RatFunc F) : RatFunc F := y / RatFunc.X ^ 3

private def ordinaryBadAtInfinity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (ordinaryTwist W).toAffine.Point → Prop
  | 0 => False
  | .some x _ _ => (ordinaryPaperX x).intDegree ≤ 0

private lemma ordinary_paper_coordinates_equation
    (W : WeierstrassCurve F)
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y) :
    ordinaryPaperY y ^ 2 + ordinaryPaperX x * ordinaryPaperY y =
      ordinaryPaperX x ^ 3 +
        (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * ordinaryPaperX x ^ 2 +
          RatFunc.C W.a₆ := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [ordinaryTwist] at heq
  unfold ordinaryPaperX ordinaryPaperY
  field_simp [RatFunc.X_ne_zero]
  linear_combination heq

private lemma intDegree_C_div_X_sq_le_zero (b : F) :
    (RatFunc.C b / RatFunc.X ^ 2).intDegree ≤ 0 := by
  by_cases hb : b = 0
  · simp [hb]
  rw [RatFunc.intDegree_div ((_root_.map_ne_zero RatFunc.C).mpr hb)
    (pow_ne_zero 2 RatFunc.X_ne_zero)]
  rw [intDegree_pow RatFunc.X_ne_zero]
  simp

private lemma ordinary_coefficient_intDegree_le_one (W : WeierstrassCurve F) :
    (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2).intDegree ≤ 1 := by
  exact intDegree_add_le_of_le (m := 1) (by norm_num) (by simp)
    ((intDegree_C_div_X_sq_le_zero W.a₆).trans (by norm_num))

private lemma ordinaryPaperY_intDegree_le_zero
    (W : WeierstrassCurve F)
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hx : (ordinaryPaperX x).intDegree ≤ 0) :
    (ordinaryPaperY y).intDegree ≤ 0 := by
  let r := ordinaryPaperX x
  let s := ordinaryPaperY y
  by_contra hsnot
  have hspos : 0 < s.intDegree := lt_of_not_ge hsnot
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hspos
    simp at hspos
  have hs2 : (s ^ 2).intDegree = 2 * s.intDegree := by
    rw [intDegree_pow hs0]
    norm_num
  have hrs : (r * s).intDegree ≤ s.intDegree := by
    simpa using intDegree_mul_le_of_le (x := r) (y := s)
      (m := 0) (n := s.intDegree) (by simpa using hspos.le) hx le_rfl
  have hlhs : (s ^ 2 + r * s).intDegree = 2 * s.intDegree := by
    rw [intDegree_add_eq_left_of_lt (pow_ne_zero 2 hs0), hs2]
    omega
  have hr3 : (r ^ 3).intDegree ≤ 0 := intDegree_pow_le_zero hx 3
  have hr2 : (r ^ 2).intDegree ≤ 0 := intDegree_pow_le_zero hx 2
  have hmiddle :
      ((RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2).intDegree ≤ 1 :=
    intDegree_mul_le_of_le (m := 1) (n := 0) (by norm_num)
      (ordinary_coefficient_intDegree_le_one W) hr2
  have hrhs :
      (r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆).intDegree ≤ 1 := by
    have hfirst := intDegree_add_le_of_le (m := 1) (by norm_num)
      (hr3.trans (by norm_num)) hmiddle
    exact intDegree_add_le_of_le (m := 1) (by norm_num) hfirst (by simp)
  have heq := ordinary_paper_coordinates_equation W hxy
  change s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ at heq
  have hlhsLe : (s ^ 2 + r * s).intDegree ≤ 1 := by rw [heq]; exact hrhs
  rw [hlhs] at hlhsLe
  omega

private lemma ordinaryPaperX_addX_Q_eq [CharP F 2]
    (W : WeierstrassCurve F)
    {x y : RatFunc F} (hx : x ≠ RatFunc.X ^ 3) :
    ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0)) =
      (ordinaryPaperY y /
          (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX, ordinaryTwist, sub_zero]
  unfold ordinaryPaperX ordinaryPaperY
  field_simp [RatFunc.X_ne_zero, hx]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  simp only [sub_eq_add_neg, CharTwo.neg_eq]
  linear_combination RatFunc.X ^ 3 * (x + RatFunc.X ^ 3) ^ 2 * htwo

/-- For a rational function `x`, the quotient `x / X ^ 2` is `X` exactly when `x = X ^ 3`. -/
private lemma ordinaryPaperX_eq_X_iff {x : RatFunc F} :
    ordinaryPaperX x = RatFunc.X ↔ x = RatFunc.X ^ 3 := by
  rw [ordinaryPaperX, div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero), ← pow_succ']

private lemma ordinaryPaperX_addX_Q_intDegree_le_zero [CharP F 2]
    (W : WeierstrassCurve F)
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hx : (ordinaryPaperX x).intDegree ≤ 0) :
    (ordinaryPaperX
      ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).intDegree ≤ 0 := by
  let r := ordinaryPaperX x
  let s := ordinaryPaperY y
  change r.intDegree ≤ 0 at hx
  have hs : s.intDegree ≤ 0 := ordinaryPaperY_intDegree_le_zero W hxy hx
  have hdiff : r - RatFunc.X ≠ 0 := sub_ne_zero.mpr (mt ordinaryPaperX_eq_X_iff.mp hxQ)
  have hdiffDegree : (r - RatFunc.X).intDegree = 1 := by
    rw [show r - RatFunc.X = -RatFunc.X + r by ring]
    rw [intDegree_add_eq_left_of_lt (neg_ne_zero.mpr RatFunc.X_ne_zero)]
    · simp
    · rw [RatFunc.intDegree_neg]
      norm_num
      omega
  have hslope : (s / (r - RatFunc.X)).intDegree ≤ 0 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    rw [RatFunc.intDegree_div hs0 hdiff, hdiffDegree]
    omega
  have hslope2 : ((s / (r - RatFunc.X)) ^ 2).intDegree ≤ 0 :=
    intDegree_pow_le_zero hslope 2
  rw [ordinaryPaperX_addX_Q_eq W hxQ]
  change ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r).intDegree ≤ 0
  have hfirst := intDegree_add_le_of_le (m := 0) (by norm_num) hslope2 hslope
  have hsecond := intDegree_add_le_of_le (m := 0) (by norm_num) hfirst
    (intDegree_C_div_X_sq_le_zero W.a₆)
  exact intDegree_add_le_of_le (m := 0) (by norm_num) hsecond hx

private lemma ordinaryBadAtInfinity_neg [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (P : (ordinaryTwist W).toAffine.Point) :
    ordinaryBadAtInfinity W (-P) ↔ ordinaryBadAtInfinity W P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      rfl

private lemma ordinaryBadAtInfinity_add_Q [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {P : (ordinaryTwist W).toAffine.Point}
    (hP : ordinaryBadAtInfinity W P) :
    ordinaryBadAtInfinity W (P + ordinaryQ W) := by
  cases P with
  | zero => simp [ordinaryBadAtInfinity] at hP
  | some x y hxy =>
      change (ordinaryPaperX x).intDegree ≤ 0 at hP
      have hx : x ≠ RatFunc.X ^ 3 := by
        intro hx
        rw [ordinaryPaperX_eq_X_iff.mpr hx] at hP
        norm_num at hP
      have hvertical :
          ¬(x = RatFunc.X ^ 3 ∧
            y = (ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0) :=
        fun h ↦ hx h.1
      rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 _ from rfl]
      rw [WeierstrassCurve.Affine.Point.add_some hvertical]
      exact ordinaryPaperX_addX_Q_intDegree_le_zero W hxy hx hP

private lemma ordinaryBadAtInfinity_sub_Q [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {P : (ordinaryTwist W).toAffine.Point}
    (hP : ordinaryBadAtInfinity W P) :
    ordinaryBadAtInfinity W (P - ordinaryQ W) := by
  have hnegP : ordinaryBadAtInfinity W (-P) :=
    (ordinaryBadAtInfinity_neg W P).mpr hP
  have hadd := ordinaryBadAtInfinity_add_Q W hnegP
  rw [show P - ordinaryQ W = -(-P + ordinaryQ W) by abel]
  exact (ordinaryBadAtInfinity_neg W (-P + ordinaryQ W)).mpr hadd

private lemma ordinaryBadAtInfinity_add_Q_iff [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (P : (ordinaryTwist W).toAffine.Point) :
    ordinaryBadAtInfinity W (P + ordinaryQ W) ↔ ordinaryBadAtInfinity W P := by
  refine ⟨fun h ↦ ?_, ordinaryBadAtInfinity_add_Q W⟩
  have hsub := ordinaryBadAtInfinity_sub_Q W h
  simpa using hsub

private lemma ordinaryPaperX_pZeroX [Finite F] :
    ordinaryPaperX (ordinaryPZeroX (F := F)) = RatFunc.X ^ Nat.card F := by
  unfold ordinaryPaperX ordinaryPZeroX
  rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
  field_simp [RatFunc.X_ne_zero]

private lemma ordinaryPZero_not_badAtInfinity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ¬ordinaryBadAtInfinity W (ordinaryPZero W) := by
  intro hbad
  change (ordinaryPaperX (ordinaryPZeroX (F := F))).intDegree ≤ 0 at hbad
  rw [ordinaryPaperX_pZeroX, intDegree_pow RatFunc.X_ne_zero] at hbad
  simp only [RatFunc.intDegree_X, mul_one] at hbad
  have hcard : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos
  omega

private lemma ordinaryPoint_not_badAtInfinity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ¬ordinaryBadAtInfinity W (ordinaryPoint W n) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simpa [ordinaryPoint] using ordinaryPZero_not_badAtInfinity W
  · intro k _ hk hbad
    apply hk
    apply (ordinaryBadAtInfinity_add_Q_iff W (ordinaryPoint W k)).mp
    rw [← ordinaryPoint_add_one W k]
    exact hbad
  · intro k _ hk hbad
    apply hk
    have hstep := ordinaryPoint_add_one W (k - 1)
    rw [show k - 1 + 1 = k by ring] at hstep
    rw [hstep]
    exact (ordinaryBadAtInfinity_add_Q_iff W (ordinaryPoint W (k - 1))).mpr hbad

private lemma ordinary_num_degree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} {x y : RatFunc F}
    {hxy : (ordinaryTwist W).toAffine.Nonsingular x y}
    (hn : ordinaryPoint W n = .some x y hxy) :
    (RatFunc.denom (ordinaryPaperX x)).natDegree <
      (RatFunc.num (ordinaryPaperX x)).natDegree := by
  have hnotBad := ordinaryPoint_not_badAtInfinity W n
  have hnotLe : ¬(ordinaryPaperX x).intDegree ≤ 0 := by
    intro hdegree
    apply hnotBad
    rw [hn]
    exact hdegree
  have hpos : 0 < (ordinaryPaperX x).intDegree := lt_of_not_ge hnotLe
  unfold RatFunc.intDegree at hpos
  omega

private def ordinaryMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    X ^ (Nat.card F + 1) + ordinaryU W

private lemma ordinaryH_derivative [CharP F 2] (W : WeierstrassCurve F) :
    (ordinaryH W).derivative = X ^ 2 := by
  unfold ordinaryH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [htwo, hthree, map_zero, map_one]
  norm_num

private lemma ordinaryU_derivative [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryU W).derivative =
      frobeniusTail (ordinaryH W) X (charTwoExponent (F := F)) +
        X ^ (Nat.card F + 1) := by
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  unfold ordinaryU
  rw [derivative_mul, derivative_X, derivative_frobeniusTail _ _ charTwoExponent_pos,
    ordinaryH_derivative, ← card_eq_two_pow (F := F), pow_sub_mul_pow _ hcard, one_mul,
    ← pow_succ']

private lemma ordinaryH_natDegree (W : WeierstrassCurve F) :
    (ordinaryH W).natDegree = 3 := by
  unfold ordinaryH
  compute_degree <;> norm_num

private lemma ordinaryU_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryU W).natDegree =
      1 + 3 * 2 ^ (charTwoExponent (F := F) - 1) := by
  unfold ordinaryU
  have htailDegree := frobeniusTail_natDegree (ordinaryH_natDegree W)
    natDegree_X_le _ (charTwoExponent_pos (F := F))
  have htail : frobeniusTail (ordinaryH W) X
      (charTwoExponent (F := F)) ≠ 0 := by
    intro hzero
    rw [hzero] at htailDegree
    simp at htailDegree
  rw [natDegree_mul X_ne_zero htail, natDegree_X, htailDegree]

/-- For a finite field `F` of characteristic two with `q = 2 ^ e` elements,
`1 + 3 * 2 ^ (e - 1) ≤ 2 * q`. -/
private lemma one_add_three_mul_half_card_le [Finite F] [CharP F 2] :
    1 + 3 * 2 ^ (charTwoExponent (F := F) - 1) ≤ 2 * Nat.card F := by
  have hcard : Nat.card F = 2 ^ (charTwoExponent (F := F) - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel charTwoExponent_pos, card_eq_two_pow]
  have hpos : 0 < 2 ^ (charTwoExponent (F := F) - 1) := pow_pos (by norm_num) _
  omega

/-- For a finite field `F` with `q` elements and a polynomial `p` over `F` of degree at most
`2 * q`, the polynomial `X ^ (2 * q + 1) + X ^ (q + 2) + p` has degree `2 * q + 1`. -/
private lemma natDegree_leading_add [Finite F] {p : F[X]} (hp : p.natDegree ≤ 2 * Nat.card F) :
    (X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) + p).natDegree = 2 * Nat.card F + 1 := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hrest : (X ^ (Nat.card F + 2) + p).natDegree ≤ 2 * Nat.card F :=
    natDegree_add_le_of_degree_le ((natDegree_X_pow_le _).trans (by omega)) hp
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  omega

private lemma ordinaryMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (ordinaryMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [ordinaryMinusOneNumerator, add_assoc]
  exact natDegree_leading_add (natDegree_add_le_of_degree_le
    ((natDegree_X_pow_le _).trans (by omega))
    ((ordinaryU_natDegree W).trans_le one_add_three_mul_half_card_le))

private lemma eval_ordinaryU [Finite F] (W : WeierstrassCurve F) (x : F) :
    (ordinaryU W).eval x =
      x * frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  simp only [ordinaryU, eval_mul, eval_X, eval_frobeniusTail]

private lemma eval_ordinaryMinusOneNumerator [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F) :
    (ordinaryMinusOneNumerator W).eval x =
      x * frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) + x ^ 2 := by
  have hxq := pow_natCard x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  simp only [ordinaryMinusOneNumerator, eval_add, eval_pow, eval_X,
    eval_ordinaryU, hx2q1, hxq2, hxq1]
  have hcancel : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel

private lemma eval_derivative_ordinaryMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) (x : F) :
    (ordinaryMinusOneNumerator W).derivative.eval x =
      x + frobeniusValue ((ordinaryH W).eval x) x
        (charTwoExponent (F := F)) := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hcoeff3 : (((Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hxq := pow_natCard x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have hxq1 : x ^ (Nat.card F + 1) = x ^ 2 := by
    rw [pow_add, hxq]
    ring
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  have hexponent3 : Nat.card F + 1 - 1 = Nat.card F := by omega
  unfold ordinaryMinusOneNumerator
  simp only [derivative_add, derivative_pow, derivative_X,
    ordinaryU_derivative, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, eval_frobeniusTail, hcoeff1, hcoeff2, hcoeff3, one_mul,
    zero_mul, hexponent1, hexponent3, hx2q, hxq, hxq1]
  have hcancel : x ^ 2 + x ^ 2 = 0 := CharTwo.add_self_eq_zero _
  linear_combination hcancel

private lemma frobeniusValue_zero_coefficient (c : F) (e : ℕ) (he : 0 < e) :
    frobeniusValue c 0 e = c ^ (2 ^ (e - 1)) := by
  induction e using Nat.twoStepInduction with
  | zero => omega
  | one => simp [frobeniusValue]
  | more e ih ih1 =>
      rw [frobeniusValue, ih1 (by omega)]
      have hexponent : 0 < 2 ^ (e + 2) - 2 := by
        have hpowpos : 0 < 2 ^ e := pow_pos (by norm_num) e
        rw [show e + 2 = (e + 1) + 1 by omega, pow_succ, pow_succ]
        omega
      rw [zero_pow (Nat.ne_of_gt hexponent), zero_mul, add_zero, ← pow_mul]
      congr 1

private lemma ordinaryTailValue_zero_ne_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    frobeniusValue ((ordinaryH W).eval 0) 0
      (charTwoExponent (F := F)) ≠ 0 := by
  rw [frobeniusValue_zero_coefficient _ _ (charTwoExponent_pos (F := F))]
  simp only [ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add]
  exact pow_ne_zero _ (ordinary_a₆_ne_zero W)

private lemma ordinaryEquation_iff_fiber
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 + x * y = (ordinaryH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₃_of_isCharTwoJNeZeroNF,
    WeierstrassCurve.a₄_of_isCharTwoJNeZeroNF, one_mul, zero_mul,
    add_zero, ordinaryH, eval_add, eval_pow, eval_X, eval_mul, eval_C]

private lemma count_roots_charTwoFrobeniusPolynomial [Finite F] (x : F) :
    Multiset.count x (charTwoFrobeniusPolynomial : F[X]).roots = 1 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  unfold charTwoFrobeniusPolynomial
  rw [@Nat.card_eq_fintype_card F fintypeF,
    FiniteField.roots_X_pow_card_sub_X]
  simp

private lemma count_roots_charTwoFrobeniusPolynomial_sq [Finite F] (x : F) :
    Multiset.count x ((charTwoFrobeniusPolynomial : F[X]) ^ 2).roots = 2 := by
  rw [Polynomial.roots_pow, Multiset.count_nsmul,
    count_roots_charTwoFrobeniusPolynomial]

/-- For a nonzero polynomial `p` over a finite field `F` with `q` elements and a point `x` of `F`,
the multiplicity of `x` as a root of the greatest common divisor of `p` and `(X ^ q - X) ^ 2` is
the minimum of two and its multiplicity as a root of `p`. -/
private lemma count_roots_gcd_charTwoFrobeniusPolynomial_sq [Finite F] {p : F[X]} (hp : p ≠ 0)
    (x : F) :
    (gcd p (charTwoFrobeniusPolynomial ^ 2)).roots.count x = min (p.rootMultiplicity x) 2 := by
  have hL : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 charTwoFrobeniusPolynomial_ne_zero
  have hG : gcd p (charTwoFrobeniusPolynomial ^ 2) ≠ 0 :=
    fun h ↦ hp ((gcd_eq_zero_iff _ _).mp h).1
  have hrootL : ((charTwoFrobeniusPolynomial : F[X]) ^ 2).rootMultiplicity x = 2 := by
    rw [← count_roots, count_roots_charTwoFrobeniusPolynomial_sq]
  rw [count_roots]
  apply le_antisymm
  · exact le_min (rootMultiplicity_le_rootMultiplicity_of_dvd hp (gcd_dvd_left _ _) x)
      ((rootMultiplicity_le_rootMultiplicity_of_dvd hL (gcd_dvd_right _ _) x).trans_eq hrootL)
  · exact (le_rootMultiplicity_iff hG).mpr (dvd_gcd
      ((le_rootMultiplicity_iff hp).mp (min_le_left _ _))
      ((le_rootMultiplicity_iff hL).mp (hrootL.symm ▸ min_le_right _ _)))

/-- Let `F` be a finite field of characteristic two, let `b, c, x` be elements of `F` with
`b ≠ 0`, let `v` be the Frobenius value of `c` and `b` at the exponent of `F`, and let `p` be a
nonzero polynomial with `p(x) = b * v + b ^ 2` whose derivative vanishes at `x` if `v = b`. Then
the minimum of two and the multiplicity of `x` as a root of `p` is two minus the number of
solutions `y` of `y ^ 2 + b * y = c`. -/
private lemma min_rootMultiplicity_eq_two_sub_card_fiber [Finite F] [CharP F 2] {p : F[X]}
    {b c x : F} (hp : p ≠ 0) (hb : b ≠ 0)
    (heval : p.eval x = b * frobeniusValue c b (charTwoExponent (F := F)) + b ^ 2)
    (hderivative : frobeniusValue c b (charTwoExponent (F := F)) = b →
      p.derivative.eval x = 0) :
    min (p.rootMultiplicity x) 2 = 2 - Nat.card (charTwoFiber b c) := by
  rcases frobeniusValue_eq_zero_or_eq (c := c) hb with hvalue | hvalue
  · have hroot : ¬p.IsRoot x := by
      rw [IsRoot, heval, hvalue, mul_zero, zero_add]
      exact pow_ne_zero 2 hb
    rw [charTwoFiber_card_eq_two_of_value_eq_zero hb hvalue, rootMultiplicity_eq_zero hroot]
    rfl
  · have hroot : p.IsRoot x := by
      rw [IsRoot, heval, hvalue, pow_two, CharTwo.add_self_eq_zero]
    rw [charTwoFiber_card_eq_zero_of_value_eq hb hvalue]
    exact min_eq_right
      ((one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hroot, hderivative hvalue⟩)

/-- Let `W` be an elliptic Weierstrass curve over a finite field `F` of characteristic two with
`q` elements, and let `b, c : F → F` be functions such that `(x, y)` satisfies the equation of `W`
exactly when `y ^ 2 + b x * y = c x`. Let `p` be a polynomial of degree `2 * q + 1` such that, for
every `x`, the minimum of two and the multiplicity of `x` as a root of `p` is two minus the number
of solutions `y` of `y ^ 2 + b x * y = c x`. Then the reduced numerator of `p / (X ^ q - X) ^ 2`
has degree equal to the number of points of `W`, including the point at infinity. -/
private lemma num_natDegree_div_eq_natCard_point [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] {p : F[X]} {b c : F → F}
    (hW : ∀ x y, W.toAffine.Equation x y ↔ y ^ 2 + b x * y = c x)
    (hdegree : p.natDegree = 2 * Nat.card F + 1)
    (hroot : ∀ x, min (p.rootMultiplicity x) 2 = 2 - Nat.card (charTwoFiber (b x) (c x))) :
    (RatFunc.num (algebraMap F[X] (RatFunc F) p /
      algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
        Nat.card W.toAffine.Point := by
  let _ : Fintype F := Fintype.ofFinite F
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hL : (charTwoFrobeniusPolynomial : F[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 charTwoFrobeniusPolynomial_ne_zero
  let e : {xy : F × F // W.toAffine.Equation xy.1 xy.2} ≃ Σ x : F, charTwoFiber (b x) (c x) :=
    { toFun := fun xy ↦ ⟨xy.1.1, ⟨xy.1.2, (hW _ _).mp xy.2⟩⟩
      invFun := fun xy ↦ ⟨(xy.1, xy.2.1), (hW _ _).mpr xy.2.2⟩ }
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one, Nat.card_congr e,
    Nat.card_sigma, ← map_pow, ManinTwist.natDegree_num_div _ _ hL]
  have hG : (gcd p (charTwoFrobeniusPolynomial ^ 2)).natDegree =
      ∑ x : F, (2 - Nat.card (charTwoFiber (b x) (c x))) := by
    rw [((charTwoFrobeniusPolynomial_splits.pow 2).of_dvd hL
      (gcd_dvd_right _ _)).natDegree_eq_card_roots,
      ← Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
    exact Finset.sum_congr rfl fun x _ ↦
      (count_roots_gcd_charTwoFrobeniusPolynomial_sq hp x).trans (hroot x)
  have hsum : (∑ x : F, (2 - Nat.card (charTwoFiber (b x) (c x)))) +
      ∑ x : F, Nat.card (charTwoFiber (b x) (c x)) = 2 * Nat.card F := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ ↦
      Nat.sub_add_cancel (charTwoFiber_card_le_two (b x) (c x))]
    simp [Nat.card_eq_fintype_card, mul_comm]
  have hmul := EuclideanDomain.mul_div_cancel' (fun h ↦ hp ((gcd_eq_zero_iff _ _).mp h).1)
    (gcd_dvd_left p (charTwoFrobeniusPolynomial ^ 2))
  have hdegreeMul := natDegree_mul (left_ne_zero_of_mul (hmul ▸ hp))
    (right_ne_zero_of_mul (hmul ▸ hp))
  rw [hmul] at hdegreeMul
  omega

private lemma rootMultiplicity_ordinaryNumerator_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) = 1 := by
  have hN : ordinaryMinusOneNumerator W ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [ordinaryMinusOneNumerator_natDegree W]; omega)
  have hroot : (ordinaryMinusOneNumerator W).IsRoot 0 := by
    change (ordinaryMinusOneNumerator W).eval 0 = 0
    rw [eval_ordinaryMinusOneNumerator]
    simp
  have hpositive : 0 <
      Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) :=
    (Polynomial.rootMultiplicity_pos hN).mpr hroot
  have hnotTwo : ¬1 <
      Polynomial.rootMultiplicity 0 (ordinaryMinusOneNumerator W) := by
    intro htwo
    have hderivativeRoot :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hN).mp htwo |>.2
    have hderivative := eval_derivative_ordinaryMinusOneNumerator W 0
    rw [show (ordinaryMinusOneNumerator W).derivative.eval 0 = 0 from
      hderivativeRoot] at hderivative
    simp only [zero_add] at hderivative
    exact ordinaryTailValue_zero_ne_zero W hderivative.symm
  omega

private lemma num_natDegree_ordinaryMinusOneRat [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
      Nat.card W.toAffine.Point := by
  have hdegree := ordinaryMinusOneNumerator_natDegree W
  refine num_natDegree_div_eq_natCard_point W (ordinaryEquation_iff_fiber W) hdegree fun x ↦ ?_
  by_cases hx : x = 0
  · rw [hx, rootMultiplicity_ordinaryNumerator_zero W, charTwoFiber_card_eq_one]
    rfl
  · refine min_rootMultiplicity_eq_two_sub_card_fiber
      (ne_zero_of_natDegree_gt (n := 0) (by omega)) hx (eval_ordinaryMinusOneNumerator W x)
      fun hvalue ↦ ?_
    rw [eval_derivative_ordinaryMinusOneNumerator, hvalue, CharTwo.add_self_eq_zero]

private lemma ordinaryPZeroX_ne_QX [Finite F] :
    ordinaryPZeroX (F := F) ≠ RatFunc.X ^ 3 := by
  intro heq
  have hdegree := congrArg RatFunc.intDegree heq
  simp only [ordinaryPZeroX] at hdegree
  rw [intDegree_pow RatFunc.X_ne_zero,
    intDegree_pow RatFunc.X_ne_zero] at hdegree
  simp only [RatFunc.intDegree_X, mul_one] at hdegree
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega

private lemma ordinaryPaperY_neg_pZeroY [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryPaperY
        ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
          (ordinaryPZeroY W)) =
      algebraMap F[X] (RatFunc F) (ordinaryU W) / RatFunc.X +
        RatFunc.X ^ Nat.card F := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist,
    ordinaryPZeroX, ordinaryPZeroY, sub_eq_add_neg, CharTwo.neg_eq]
  unfold ordinaryPaperY
  rw [map_mul, map_pow, RatFunc.algebraMap_X]
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma algebraMap_charTwoFrobeniusPolynomial [Finite F] [CharP F 2] :
    algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial =
      RatFunc.X ^ Nat.card F + RatFunc.X := by
  simp only [charTwoFrobeniusPolynomial, sub_eq_add_neg, CharTwo.neg_eq,
    map_add, map_pow, RatFunc.algebraMap_X]

private lemma ordinaryPaperX_negPZero_add_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (ordinaryPZeroX (F := F))
          (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (ordinaryPZeroX (F := F))
            (RatFunc.X ^ 3)
            ((ordinaryTwist W).toAffine.negY (ordinaryPZeroX (F := F))
              (ordinaryPZeroY W)) 0)) =
      algebraMap F[X] (RatFunc F) (ordinaryMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2 := by
  rw [ordinaryPaperX_addX_Q_eq W ordinaryPZeroX_ne_QX]
  rw [ordinaryPaperX_pZeroX, ordinaryPaperY_neg_pZeroY W]
  rw [algebraMap_charTwoFrobeniusPolynomial]
  simp only [ordinaryMinusOneNumerator, map_add, map_pow,
    RatFunc.algebraMap_X, sub_eq_add_neg, CharTwo.neg_eq]
  let q := Nat.card F
  let t : RatFunc F := RatFunc.X
  let r := t ^ q
  let u := algebraMap F[X] (RatFunc F) (ordinaryU W)
  let a := RatFunc.C W.a₂
  let b := RatFunc.C W.a₆
  let s := u / t + r
  let L := r + t
  let n := t ^ (2 * q + 1) + t ^ (q + 2) + t ^ (q + 1) + u
  change (s / L) ^ 2 + s / L + b / t ^ 2 + r = n / L ^ 2
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hL : L ≠ 0 := by
    dsimp only [L, r, t, q]
    rw [← algebraMap_charTwoFrobeniusPolynomial (F := F)]
    exact RatFunc.algebraMap_ne_zero
      (charTwoFrobeniusPolynomial_ne_zero (F := F))
  have hu := congrArg (algebraMap F[X] (RatFunc F)) (ordinaryU_identity W)
  rw [ordinaryH_pow_card W] at hu
  simp only [ordinaryH, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C] at hu
  change u ^ 2 + t ^ (q + 1) * u =
    t ^ 2 * (t ^ (3 * q) + a * t ^ (2 * q) + b) +
      t ^ (2 * q) * (t ^ 3 + a * t ^ 2 + b) at hu
  have htq1 : t ^ (q + 1) = t * r := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have ht2q : t ^ (2 * q) = r ^ 2 := by
    dsimp only [r]
    calc
      t ^ (2 * q) = t ^ (q * 2) := by congr 1; omega
      _ = (t ^ q) ^ 2 := pow_mul t q 2
  have ht3q : t ^ (3 * q) = r ^ 3 := by
    dsimp only [r]
    calc
      t ^ (3 * q) = t ^ (q * 3) := by congr 1; omega
      _ = (t ^ q) ^ 3 := pow_mul t q 3
  rw [htq1, ht2q, ht3q] at hu
  have hu' : u ^ 2 + t * r * u =
      t ^ 2 * r ^ 3 + b * t ^ 2 + t ^ 3 * r ^ 2 + b * r ^ 2 := by
    have hcancel : a * t ^ 2 * r ^ 2 + a * t ^ 2 * r ^ 2 = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination hu + hcancel
  dsimp only [s, n]
  field_simp [ht, hL]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  linear_combination hu' +
    (u * t * t ^ q + t * t ^ q * b + t ^ 2 * t ^ (q * 2) +
      t ^ 2 * t ^ (q * 3) + t ^ 2 * b + t ^ 3 * t ^ (q * 2) +
        t ^ (q * 2) * b) * htwo

private lemma ordinary_product_formula {R : Type*} [CommRing R] [CharP R 2]
    (t f g b z : R)
    (curve : z ^ 2 + t * f * g * z + t ^ 2 * f ^ 3 * g +
      b * t ^ 2 * g ^ 4 + t ^ 3 * f ^ 2 * g ^ 2 + b * f ^ 2 * g ^ 2 = 0) :
    (t * f * (t * g + f) + t * f * g + z) *
        (t * f * (t * g + f) + z) =
      (t ^ 2 * f ^ 2 + b * g ^ 2) * (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination curve +
    (-t * f * g ^ 3 * b + t * f ^ 2 * z + t ^ 2 * f * g * z -
      t ^ 2 * g ^ 4 * b - f ^ 2 * g ^ 2 * b) * htwo

private def ordinaryNeighborFirst (W : WeierstrassCurve F) (f g : F[X]) : F[X] :=
  (X * f) ^ 2 + C W.a₆ * g ^ 2

private def ordinaryNeighborSecond (f g : F[X]) : F[X] :=
  X * f * g

private def neighborDenominator (f g : F[X]) : F[X] :=
  (X * g + f) ^ 2

/-- Let `f, p` be polynomials over `F` with `f ≠ 0` and `p` of degree less than
`2 * f.natDegree + 2`. Then `(X * f) ^ 2 + p` has degree `2 * f.natDegree + 2`. -/
private lemma natDegree_X_mul_sq_add {f p : F[X]} (hf : f ≠ 0)
    (hp : p.natDegree < 2 * f.natDegree + 2) :
    ((X * f) ^ 2 + p).natDegree = 2 * f.natDegree + 2 := by
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [natDegree_pow, natDegree_X_mul hf]
    ring
  rw [natDegree_add_eq_left_of_natDegree_lt (hmain ▸ hp), hmain]

/-- Let `p` be a prime polynomial over `F`, let `a` be a nonzero element of `F` and let `g` be a
polynomial. If `p` divides `C a * g ^ 2`, then `p` divides `g`. -/
private lemma dvd_of_dvd_C_mul_sq {p g : F[X]} {a : F} (hp : Prime p) (ha : a ≠ 0)
    (h : p ∣ C a * g ^ 2) : p ∣ g :=
  hp.dvd_of_dvd_pow ((isUnit_C.mpr ha.isUnit).dvd_mul_left.mp h)

/-- The numerator of a rational function `r` is `r` times its denominator, as rational
functions. -/
private lemma algebraMap_num_eq (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) r.num = r * algebraMap F[X] (RatFunc F) r.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp r.num_div_denom

/-- Let `r, a` be rational functions and let `p` be a polynomial equal to `a` times the square of
the denominator of `r`. Then `p` divided by the neighbour denominator of the numerator and
denominator of `r` is `a / (X + r) ^ 2`. -/
private lemma algebraMap_div_neighborDenominator (r : RatFunc F) {p : F[X]} {a : RatFunc F}
    (hp : algebraMap F[X] (RatFunc F) p = algebraMap F[X] (RatFunc F) r.denom ^ 2 * a) :
    algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      a / (RatFunc.X + r) ^ 2 := by
  rw [hp, neighborDenominator, map_pow, map_add, map_mul, RatFunc.algebraMap_X,
    algebraMap_num_eq, ← add_mul, mul_pow, mul_comm ((RatFunc.X + r) ^ 2)]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero r.denom_ne_zero))

private lemma ordinaryNeighborFirst_natDegree
    (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
    (hdegree : g.natDegree < f.natDegree) :
    (ordinaryNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  refine natDegree_X_mul_sq_add hf ?_
  calc
    (C W.a₆ * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
    _ < 2 * f.natDegree + 2 := by omega

private lemma ordinaryNeighbor_primitive [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
    PrimitiveTriple (ordinaryNeighborFirst W f g)
      (ordinaryNeighborSecond f g) (neighborDenominator f g) := by
  apply primitiveTriple_of_no_common_irreducible
    (pow_ne_zero 2 hden)
  intro p hp hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpD : p ∣ X * g + f := hprime.dvd_of_dvd_pow hpDen
  have forceG (hpXf : p ∣ X * f) : p ∣ g :=
    dvd_of_dvd_C_mul_sq hprime (ordinary_a₆_ne_zero W)
      ((dvd_add_right (hpXf.trans (dvd_pow_self _ two_ne_zero))).mp hpFirst)
  have commonDvd (hpf : p ∣ f) (hpg : p ∣ g) : False :=
    hp.not_isUnit (hfg.isUnit_of_dvd' hpf hpg)
  rcases hprime.dvd_mul.mp hpSecond with hpXf | hpg
  · rcases hprime.dvd_mul.mp hpXf with hpX | hpf
    · exact commonDvd ((dvd_add_right (hpX.mul_right g)).mp hpD) (forceG hpXf)
    · exact commonDvd hpf (forceG hpXf)
  · exact commonDvd ((dvd_add_right (hpg.mul_left X)).mp hpD) hpg

private lemma ordinaryNeighborFirst_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (ordinaryNeighborFirst W r.num r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
        (RatFunc.X + r) ^ 2 := by
  refine algebraMap_div_neighborDenominator r ?_
  simp only [ordinaryNeighborFirst, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, algebraMap_num_eq]
  ring

private lemma ordinaryNeighborSecond_ratio (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (ordinaryNeighborSecond r.num r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  refine algebraMap_div_neighborDenominator r ?_
  simp only [ordinaryNeighborSecond, map_mul, RatFunc.algebraMap_X,
    algebraMap_num_eq]
  ring

private lemma ordinary_neighbor_plus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    (s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
      (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * s) /
        (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma ordinary_neighbor_minus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
      (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * r + RatFunc.X * s) /
        (RatFunc.X + r) ^ 2 := by
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  rw [ordinary_neighbor_plus W (s := s + r)
    (by linear_combination heq + (r * s + r ^ 2) * htwo) hdiff]
  ring

private lemma ordinary_neighbor_pair_product [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) *
      (((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
        (RatFunc.X + r) ^ 2 := by
  rw [ordinary_neighbor_plus W heq hdiff,
    ordinary_neighbor_minus W heq hdiff]
  have heq' := heq
  field_simp [RatFunc.X_ne_zero] at heq'
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  have hformula := ordinary_product_formula RatFunc.X r 1
    (RatFunc.C W.a₆) (RatFunc.X * s) (by
      linear_combination heq' +
        (r ^ 2 * (r * RatFunc.X ^ 2 + (RatFunc.X ^ 3 + RatFunc.C W.a₆)) +
          RatFunc.X ^ 2 * RatFunc.C W.a₆) * htwo)
  field_simp [hdiff]
  linear_combination hformula

private lemma ordinary_neighbor_pair_sum [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) +
      (((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
      RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff', RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero]
  ring

private lemma ordinaryPaperY_negY [CharP F 2]
    (W : WeierstrassCurve F) (x y : RatFunc F) :
    ordinaryPaperY ((ordinaryTwist W).toAffine.negY x y) =
      ordinaryPaperY y + ordinaryPaperX x := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist,
    sub_eq_add_neg, CharTwo.neg_eq]
  unfold ordinaryPaperY ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma neighborPolynomial_ne_zero (r : RatFunc F)
    (hdiff : RatFunc.X + r ≠ 0) : X * r.denom + r.num ≠ 0 := by
  intro hzero
  have hden : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hmap := congrArg (algebraMap F[X] (RatFunc F)) hzero
  simp only [map_add, map_mul, RatFunc.algebraMap_X, map_zero] at hmap
  rw [algebraMap_num_eq] at hmap
  apply hdiff
  exact (mul_eq_zero.mp (show
    (RatFunc.X + r) * algebraMap F[X] (RatFunc F) r.denom = 0 by
      linear_combination hmap)).resolve_right hden

/-- Let `r, s, t` be rational functions over `F` such that `X + r ≠ 0` and the reduced denominators
of `s` and `t` have degree less than their reduced numerators. Let `a, b` be polynomials such that
`a` has degree `2 * r.num.natDegree + 2` and `a`, `b` and the neighbour denominator `c` of the
numerator and denominator of `r` form a primitive triple. If `a / c = t * s` and `b / c = t + s`,
then the degrees of the reduced numerators of `s` and `t` add up to `2 * r.num.natDegree + 2`. -/
private lemma num_natDegree_add_of_neighbors {r s t : RatFunc F} {a b : F[X]}
    (hdiff : RatFunc.X + r ≠ 0) (hs : s.denom.natDegree < s.num.natDegree)
    (ht : t.denom.natDegree < t.num.natDegree) (ha : a.natDegree = 2 * r.num.natDegree + 2)
    (hprimitive : PrimitiveTriple a b (neighborDenominator r.num r.denom))
    (hprod : algebraMap F[X] (RatFunc F) a /
      algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) = t * s)
    (hsum : algebraMap F[X] (RatFunc F) b /
      algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) = t + s) :
    s.num.natDegree + t.num.natDegree = 2 * r.num.natDegree + 2 :=
  (projective_first_natDegree hprimitive (pow_ne_zero 2 (neighborPolynomial_ne_zero _ hdiff))
    (ratFunc_ne_zero_of_num_degree_gt hs) (ratFunc_ne_zero_of_num_degree_gt ht)
    (hprod.trans (mul_comm _ _)) (hsum.trans (add_comm _ _))).symm.trans ha

private lemma ordinary_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hdegree : (ordinaryPaperX x).denom.natDegree <
      (ordinaryPaperX x).num.natDegree)
    (hdegreeMinus :
      (ordinaryPaperX ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.negY x y) 0))).denom.natDegree <
      (ordinaryPaperX ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.negY x y) 0))).num.natDegree)
    (hdegreePlus :
      (ordinaryPaperX ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).denom.natDegree <
      (ordinaryPaperX ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).num.natDegree) :
    (ordinaryPaperX ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.negY x y) 0))).num.natDegree +
      (ordinaryPaperX ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).num.natDegree =
      2 * (ordinaryPaperX x).num.natDegree + 2 := by
  have hdiff : RatFunc.X + ordinaryPaperX x ≠ 0 := fun hzero ↦
    hxQ (ordinaryPaperX_eq_X_iff.mp (by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero))
  refine num_natDegree_add_of_neighbors hdiff hdegreeMinus hdegreePlus
    (ordinaryNeighborFirst_natDegree W
      (RatFunc.num_ne_zero (ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree)
    (ordinaryNeighbor_primitive W (RatFunc.isCoprime_num_denom _)
      (neighborPolynomial_ne_zero _ hdiff)) ?_ ?_
  · rw [ordinaryNeighborFirst_ratio, ordinaryPaperX_addX_Q_eq W hxQ,
      ordinaryPaperX_addX_Q_eq W hxQ, ordinaryPaperY_negY W]
    exact (ordinary_neighbor_pair_product W
      (ordinary_paper_coordinates_equation W hxy) hdiff).symm
  · rw [ordinaryNeighborSecond_ratio, ordinaryPaperX_addX_Q_eq W hxQ,
      ordinaryPaperX_addX_Q_eq W hxQ, ordinaryPaperY_negY W]
    exact (ordinary_neighbor_pair_sum W hdiff).symm

private lemma ordinaryQ_y_ne_negY [CharP F 2]
    (W : WeierstrassCurve F) :
    (0 : RatFunc F) ≠
      (ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0 := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  simpa only [add_zero] using
    (mul_ne_zero (RatFunc.X_ne_zero (K := F))
      (pow_ne_zero 3 (RatFunc.X_ne_zero (K := F)))).symm

private def ordinaryDoubleNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 + C W.a₆

private lemma ordinaryPaperX_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)) =
      algebraMap F[X] (RatFunc F) (ordinaryDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (X ^ 2) := by
  rw [(ordinaryTwist W).toAffine.slope_of_Y_ne rfl
    (ordinaryQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    ordinaryTwist, ordinaryPaperX, map_add, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ordinaryDoubleNumerator, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  field_simp [RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma ordinaryDoubleNumerator_natDegree (W : WeierstrassCurve F) :
    (ordinaryDoubleNumerator W).natDegree = 4 := by
  unfold ordinaryDoubleNumerator
  compute_degree
  norm_num

private lemma ordinaryDoubleNumerator_coprime [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    IsCoprime (ordinaryDoubleNumerator W) (X ^ 2) := by
  have hb := ordinary_a₆_ne_zero W
  refine ⟨C W.a₆⁻¹, C W.a₆⁻¹ * X ^ 2, ?_⟩
  unfold ordinaryDoubleNumerator
  have hinv : C W.a₆⁻¹ * C W.a₆ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hb, C_1]
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination hinv + X ^ 4 * C W.a₆⁻¹ * htwo

private lemma ordinary_num_natDegree_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (ordinaryDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (X ^ 2))).natDegree = 4 := by
  rw [ManinTwist.natDegree_num_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := ordinaryDoubleNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (pow_ne_zero 2 X_ne_zero) (ordinaryDoubleNumerator_coprime W)]
  exact ordinaryDoubleNumerator_natDegree W

private lemma ordinary_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  refine degreeData_of_twist ordinaryPaperX
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryPZero_equation W))
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W))
    ordinaryPZeroX_ne_QX (ordinaryQ_y_ne_negY W) ?_ ?_
    (fun n _ _ _ ↦ ordinary_num_degree W (n := n))
    (ordinary_generic_neighbor_degree_identity W) ?_ ?_
  · simp [ordinaryPaperX_eq_X_iff.mpr rfl]
  · rw [ordinaryPaperX_doubleQ W, ordinary_num_natDegree_doubleQ W]
  · rw [ordinaryPaperX_pZeroX, num_natDegree_X_pow]
  · rw [ordinaryPaperX_negPZero_add_Q W, num_natDegree_ordinaryMinusOneRat W]

private def superH (W : WeierstrassCurve F) : F[X] :=
  X ^ 3 + C W.a₄ * X + C W.a₆

private def superV [Finite F] (W : WeierstrassCurve F) : F[X] :=
  frobeniusTail (superH W) (C W.a₃) (charTwoExponent (F := F))

private lemma superH_pow_card [Finite F] (W : WeierstrassCurve F) :
    superH W ^ Nat.card F =
      X ^ (3 * Nat.card F) + C W.a₄ * X ^ Nat.card F + C W.a₆ := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F fintypeF]
  rw [← @FiniteField.Polynomial.expand_card F _ fintypeF]
  simp only [superH, map_add, map_mul, map_pow, Polynomial.expand_X,
    Polynomial.expand_C]
  ring

private lemma super_a₃_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    W.a₃ ≠ 0 := by
  have h := W.Δ'.ne_zero
  rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
  intro ha
  apply h
  simp [ha]

private lemma superV_identity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superV W ^ 2 + C W.a₃ * superV W =
      superH W ^ Nat.card F + superH W := by
  have htail := frobeniusTail_identity (superH W) (C W.a₃)
    (charTwoExponent (F := F))
  rw [← card_eq_two_pow (F := F)] at htail
  have hCq : C W.a₃ ^ Nat.card F = C W.a₃ := by rw [← map_pow, pow_natCard]
  have hCq1 : C W.a₃ ^ (2 * (Nat.card F - 1)) = 1 := by
    rw [show 2 * (Nat.card F - 1) = (Nat.card F - 1) * 2 by omega,
      pow_mul, ← map_pow, pow_natCard_sub_one (super_a₃_ne_zero W), map_one, one_pow]
  rw [hCq, hCq1, one_mul] at htail
  exact htail

private def superTwist (W : WeierstrassCurve F) : WeierstrassCurve (RatFunc F) :=
  ⟨0, 0, RatFunc.C W.a₃, RatFunc.C W.a₄,
    RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X⟩

private lemma superTwist_discriminant [CharP F 2]
    (W : WeierstrassCurve F) : (superTwist W).Δ = RatFunc.C W.a₃ ^ 4 := by
  simp only [superTwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, sub_zero, CharTwo.neg_eq]
  ring_nf
  rw [CharTwo.neg_eq]

private instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] : (superTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, superTwist_discriminant,
    isUnit_iff_ne_zero]
  exact pow_ne_zero 4 ((_root_.map_ne_zero RatFunc.C).mpr (super_a₃_ne_zero W))

private lemma superQ_equation [CharP F 2] (W : WeierstrassCurve F) :
    (superTwist W).toAffine.Equation RatFunc.X 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [superTwist]

private def superPZeroX [Finite F] : RatFunc F := RatFunc.X ^ Nat.card F

private def superPZeroY [Finite F] (W : WeierstrassCurve F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (superV W)

private lemma super_pZero_polynomial_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superV W ^ 2 + C W.a₃ * superV W =
      (X ^ Nat.card F) ^ 3 + C W.a₄ * X ^ Nat.card F +
        (X ^ 3 + C W.a₄ * X) := by
  rw [superV_identity W, superH_pow_card W]
  unfold superH
  ring_nf
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination C W.a₆ * htwo

private lemma superPZero_equation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.Equation (superPZeroX (F := F))
      (superPZeroY W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (algebraMap F[X] (RatFunc F))
    (super_pZero_polynomial_equation W)
  simpa only [superTwist, superPZeroX, superPZeroY, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, add_zero] using h

private lemma super_coordinates_equation
    (W : WeierstrassCurve F)
    {x y : RatFunc F} (hxy : (superTwist W).toAffine.Nonsingular x y) :
    y ^ 2 + RatFunc.C W.a₃ * y =
      x ^ 3 + RatFunc.C W.a₄ * x +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [superTwist, zero_mul, add_zero] at heq
  linear_combination heq

private lemma super_num_degree [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {x y : RatFunc F} (hxy : (superTwist W).toAffine.Nonsingular x y) :
    (RatFunc.denom x).natDegree < (RatFunc.num x).natDegree := by
  have hCa : RatFunc.C W.a₃ ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr (super_a₃_ne_zero W)
  have heq := super_coordinates_equation W hxy
  have hxpos : 0 < x.intDegree := by
    by_contra hxnot
    have hx : x.intDegree ≤ 0 := le_of_not_gt hxnot
    let lower := x ^ 3 + RatFunc.C W.a₄ * x + RatFunc.C W.a₄ * RatFunc.X
    have hx3 : (x ^ 3).intDegree ≤ 0 := intDegree_pow_le_zero hx 3
    have hbx : (RatFunc.C W.a₄ * x).intDegree ≤ 0 := by
      simpa using intDegree_mul_le_of_le (x := RatFunc.C W.a₄) (y := x)
        (m := 0) (n := 0) (by norm_num) (by simp) hx
    have hbX : (RatFunc.C W.a₄ * RatFunc.X).intDegree ≤ 1 := by
      simpa using intDegree_mul_le_of_le
        (x := RatFunc.C W.a₄) (y := RatFunc.X)
        (m := 0) (n := 1) (by norm_num) (by simp) (by simp)
    have hlower : lower.intDegree ≤ 1 := by
      dsimp only [lower]
      have hfirst := intDegree_add_le_of_le (m := 1) (by norm_num)
        (hx3.trans (by norm_num)) (hbx.trans (by norm_num))
      exact intDegree_add_le_of_le (m := 1) (by norm_num) hfirst hbX
    have hX3 : (RatFunc.X ^ 3 : RatFunc F).intDegree = 3 := by
      rw [intDegree_pow RatFunc.X_ne_zero]
      norm_num
    have hrhs : (RatFunc.X ^ 3 + lower).intDegree = 3 := by
      rw [intDegree_add_eq_left_of_lt (pow_ne_zero 3 RatFunc.X_ne_zero)]
      · exact hX3
      · rw [hX3]
        omega
    have heq' :
        y ^ 2 + RatFunc.C W.a₃ * y = RatFunc.X ^ 3 + lower := by
      dsimp only [lower]
      linear_combination heq
    by_cases hy0 : y = 0
    · subst y
      have hrhs0 : RatFunc.X ^ 3 + lower = 0 := by
        simpa using heq'.symm
      rw [hrhs0] at hrhs
      norm_num at hrhs
    by_cases hy : y.intDegree ≤ 0
    · have hy2 : (y ^ 2).intDegree ≤ 0 := intDegree_pow_le_zero hy 2
      have hay : (RatFunc.C W.a₃ * y).intDegree ≤ 0 := by
        simpa using intDegree_mul_le_of_le (x := RatFunc.C W.a₃) (y := y)
          (m := 0) (n := 0) (by norm_num) (by simp) hy
      have hlhs : (y ^ 2 + RatFunc.C W.a₃ * y).intDegree ≤ 0 :=
        intDegree_add_le_of_le (m := 0) (by norm_num) hy2 hay
      have hdegrees := congrArg RatFunc.intDegree heq'
      rw [hrhs] at hdegrees
      omega
    · have hypos : 0 < y.intDegree := lt_of_not_ge hy
      have hy2 : (y ^ 2).intDegree = 2 * y.intDegree := by
        rw [intDegree_pow hy0]
        norm_num
      have hay : (RatFunc.C W.a₃ * y).intDegree = y.intDegree := by
        rw [RatFunc.intDegree_mul hCa hy0]
        simp
      have hlhs :
          (y ^ 2 + RatFunc.C W.a₃ * y).intDegree = 2 * y.intDegree := by
        rw [intDegree_add_eq_left_of_lt (pow_ne_zero 2 hy0), hy2]
        rw [hay]
        omega
      have hdegrees := congrArg RatFunc.intDegree heq'
      rw [hlhs, hrhs] at hdegrees
      omega
  unfold RatFunc.intDegree at hxpos
  omega

private def superMinusOneNumerator [Finite F]
    (W : WeierstrassCurve F) : F[X] :=
  X ^ (2 * Nat.card F + 1) + X ^ (Nat.card F + 2) +
    C W.a₄ * (X ^ Nat.card F + X) + C W.a₃ * superV W + C (W.a₃ ^ 2)

private lemma superH_natDegree (W : WeierstrassCurve F) :
    (superH W).natDegree = 3 := by
  unfold superH
  compute_degree <;> norm_num

private lemma superV_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (superV W).natDegree = 3 * 2 ^ (charTwoExponent (F := F) - 1) :=
  frobeniusTail_natDegree (superH_natDegree W) (by simp) _
    (charTwoExponent_pos (F := F))

private lemma superMinusOneNumerator_natDegree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) :
    (superMinusOneNumerator W).natDegree = 2 * Nat.card F + 1 := by
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hV : (superV W).natDegree ≤ 2 * Nat.card F := by
    have hhalf := one_add_three_mul_half_card_le (F := F)
    rw [superV_natDegree W]
    omega
  rw [superMinusOneNumerator, add_assoc, add_assoc]
  refine natDegree_leading_add (natDegree_add_le_of_degree_le ?_
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hV) (by simp)))
  exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
    ((natDegree_X_pow_le _).trans (by omega)) (natDegree_X_le.trans (by omega)))

private lemma eval_superV [Finite F] (W : WeierstrassCurve F) (x : F) :
    (superV W).eval x =
      frobeniusValue ((superH W).eval x) W.a₃
        (charTwoExponent (F := F)) := by
  simp only [superV, eval_frobeniusTail, eval_C]

private lemma eval_superMinusOneNumerator [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) (x : F) :
    (superMinusOneNumerator W).eval x =
      W.a₃ * frobeniusValue ((superH W).eval x) W.a₃
        (charTwoExponent (F := F)) + W.a₃ ^ 2 := by
  have hxq := pow_natCard x
  have hx2q1 : x ^ (2 * Nat.card F + 1) = x ^ 3 := by
    calc
      x ^ (2 * Nat.card F + 1) = x ^ (2 * Nat.card F) * x := pow_succ _ _
      _ = (x ^ Nat.card F) ^ 2 * x := by
        rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul]
      _ = x ^ 3 := by rw [hxq]; ring
  have hxq2 : x ^ (Nat.card F + 2) = x ^ 3 := by
    rw [pow_add, hxq]
    ring
  simp only [superMinusOneNumerator, eval_add, eval_mul, eval_pow, eval_X,
    eval_C, eval_superV, hx2q1, hxq2, hxq]
  have hcancel₁ : x ^ 3 + x ^ 3 = 0 := CharTwo.add_self_eq_zero _
  have hcancel₂ : W.a₄ * (x + x) = 0 := by rw [CharTwo.add_self_eq_zero, mul_zero]
  linear_combination hcancel₁ + hcancel₂

private lemma superEquation_iff_fiber
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] (x y : F) :
    W.toAffine.Equation x y ↔
      y ^ 2 + W.a₃ * y = (superH W).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.a₁_of_isCharTwoJEqZeroNF,
    WeierstrassCurve.a₂_of_isCharTwoJEqZeroNF, zero_mul, add_zero,
    superH, eval_add, eval_pow, eval_X, eval_mul, eval_C]

private lemma superPZeroX_ne_QX [Finite F] :
    superPZeroX (F := F) ≠ RatFunc.X := by
  intro heq
  have hdegree := congrArg RatFunc.intDegree heq
  simp only [superPZeroX] at hdegree
  rw [intDegree_pow RatFunc.X_ne_zero] at hdegree
  simp only [RatFunc.intDegree_X, mul_one] at hdegree
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  omega

private lemma superX_negPZero_add_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.addX (superPZeroX (F := F)) RatFunc.X
        ((superTwist W).toAffine.slope (superPZeroX (F := F)) RatFunc.X
          ((superTwist W).toAffine.negY (superPZeroX (F := F))
            (superPZeroY W)) 0) =
      algebraMap F[X] (RatFunc F) (superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne superPZeroX_ne_QX]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    superTwist, superPZeroX, superPZeroY, zero_mul, add_zero,
    sub_eq_add_neg, CharTwo.neg_eq]
  rw [algebraMap_charTwoFrobeniusPolynomial]
  simp only [superMinusOneNumerator, map_add, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hL : (RatFunc.X ^ Nat.card F + RatFunc.X : RatFunc F) ≠ 0 := by
    rw [← algebraMap_charTwoFrobeniusPolynomial (F := F)]
    exact RatFunc.algebraMap_ne_zero
      (charTwoFrobeniusPolynomial_ne_zero (F := F))
  have hv := congrArg (algebraMap F[X] (RatFunc F)) (superV_identity W)
  rw [superH_pow_card W] at hv
  simp only [superH, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C] at hv
  field_simp [hL]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  linear_combination hv +
    ((algebraMap F[X] (RatFunc F)) (superV W) * RatFunc.C W.a₃ +
      RatFunc.X ^ (Nat.card F * 3) + RatFunc.C W.a₄ *
        RatFunc.X ^ Nat.card F + RatFunc.C W.a₆ + RatFunc.X ^ 3 +
      RatFunc.C W.a₄ * RatFunc.X + RatFunc.C W.a₆) * htwo +
    (-((algebraMap F[X] (RatFunc F)) (superV W) * RatFunc.C W.a₃) +
      RatFunc.X * RatFunc.X ^ (Nat.card F * 2) -
      RatFunc.X * RatFunc.C W.a₄ +
      RatFunc.X ^ 2 * RatFunc.X ^ Nat.card F -
      RatFunc.X ^ Nat.card F * RatFunc.C W.a₄ - RatFunc.C W.a₆) * htwo

private lemma superH_derivative [CharP F 2] (W : WeierstrassCurve F) :
    (superH W).derivative = X ^ 2 + C W.a₄ := by
  unfold superH
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C]
  have htwo : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
  have hthree : ((3 : ℕ) : F) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.cast_add, htwo,
      Nat.cast_one, zero_add]
  rw [hthree, map_one]
  norm_num

private lemma eval_derivative_superMinusOneNumerator [Finite F]
    [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] (x : F) :
    (superMinusOneNumerator W).derivative.eval x = 0 := by
  let fintypeF : Fintype F := Fintype.ofFinite F
  have hqcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [@Nat.card_eq_fintype_card F fintypeF]
    exact Nat.cast_card_eq_zero F
  have hcoeff1 : (((2 * Nat.card F + 1 : ℕ) : F)) = 1 := by
    push_cast
    rw [hqcast]
    ring
  have hcoeff2 : (((Nat.card F + 2 : ℕ) : F)) = 0 := by
    push_cast
    rw [hqcast, zero_add]
    exact CharTwo.two_eq_zero
  have hxq := pow_natCard x
  have hx2q : x ^ (2 * Nat.card F) = x ^ 2 := by
    rw [show 2 * Nat.card F = Nat.card F * 2 by omega, pow_mul, hxq]
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hamul : W.a₃ * W.a₃ ^ (Nat.card F - 2) = 1 := by
    rw [← pow_succ', show Nat.card F - 2 + 1 = Nat.card F - 1 by omega,
      pow_natCard_sub_one (super_a₃_ne_zero W)]
  have hexponent1 : 2 * Nat.card F + 1 - 1 = 2 * Nat.card F := by omega
  unfold superMinusOneNumerator superV
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  rw [derivative_frobeniusTail _ _ (charTwoExponent_pos (F := F)), superH_derivative]
  rw [← card_eq_two_pow (F := F)]
  simp only [derivative_pow, derivative_X, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, eval_one, hcoeff1, hcoeff2, one_mul, zero_mul,
    hexponent1, hx2q, hqcast, add_zero]
  rw [← mul_assoc, hamul, one_mul]
  simp only [mul_one, zero_add]
  exact CharTwo.add_self_eq_zero (x ^ 2 + W.a₄)

private lemma num_natDegree_superMinusOneRat [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (superMinusOneNumerator W) /
        algebraMap F[X] (RatFunc F) charTwoFrobeniusPolynomial ^ 2)).natDegree =
      Nat.card W.toAffine.Point := by
  have hdegree := superMinusOneNumerator_natDegree W
  exact num_natDegree_div_eq_natCard_point W (superEquation_iff_fiber W) hdegree fun x ↦
    min_rootMultiplicity_eq_two_sub_card_fiber (ne_zero_of_natDegree_gt (n := 0) (by omega))
      (super_a₃_ne_zero W) (eval_superMinusOneNumerator W x)
      fun _ ↦ eval_derivative_superMinusOneNumerator W x

private lemma super_product_formula {R : Type*} [CommRing R] [CharP R 2]
    (t f g a b z : R)
    (curve : z ^ 2 + a * g ^ 2 * z + f ^ 3 * g + b * f * g ^ 3 +
      t ^ 3 * g ^ 4 + b * t * g ^ 4 = 0) :
    ((t * f + b * g) * (t * g + f) + a * z + a ^ 2 * g ^ 2) *
        ((t * f + b * g) * (t * g + f) + a * z) =
      (t ^ 2 * f ^ 2 + b ^ 2 * g ^ 2 + a ^ 2 * g * (t * g + f)) *
        (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination a ^ 2 * curve +
    (-t * f ^ 2 * g ^ 2 * a ^ 2 + t * f ^ 2 * a * z +
      t * f ^ 3 * b * g + t * b * g ^ 2 * a * z + t ^ 2 * f * g * a * z -
      t ^ 2 * f * g ^ 3 * a ^ 2 + 2 * t ^ 2 * f ^ 2 * b * g ^ 2 +
      t ^ 3 * f * b * g ^ 3 - t ^ 3 * g ^ 4 * a ^ 2 +
      f * b * g * a * z - f ^ 3 * g * a ^ 2) * htwo

private def superNeighborFirst (W : WeierstrassCurve F) (f g : F[X]) : F[X] :=
  (X * f) ^ 2 + (C (W.a₄ ^ 2) * g ^ 2 +
    C (W.a₃ ^ 2) * g * (X * g + f))

private def superNeighborSecond (W : WeierstrassCurve F) (g : F[X]) : F[X] :=
  C (W.a₃ ^ 2) * g ^ 2

private lemma superNeighborFirst_natDegree
    (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
    (hdegree : g.natDegree < f.natDegree) :
    (superNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  have hfirst : (C (W.a₄ ^ 2) * g ^ 2).natDegree ≤ 2 * g.natDegree := by
    calc
      (C (W.a₄ ^ 2) * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
  have hXg : (X * g).natDegree ≤ f.natDegree := by
    calc
      (X * g).natDegree ≤ X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ f.natDegree := by rw [Polynomial.natDegree_X]; omega
  have hD : (X * g + f).natDegree ≤ f.natDegree :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hXg le_rfl)
  have hsecond :
      (C (W.a₃ ^ 2) * g * (X * g + f)).natDegree ≤
        g.natDegree + f.natDegree := by
    calc
      (C (W.a₃ ^ 2) * g * (X * g + f)).natDegree ≤
          (C (W.a₃ ^ 2) * g).natDegree + (X * g + f).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ g.natDegree + f.natDegree :=
        Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) hD
  refine natDegree_X_mul_sq_add hf ((Polynomial.natDegree_add_le _ _).trans_lt ?_)
  rw [max_lt_iff]
  constructor <;> omega

private lemma superNeighbor_primitive [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF]
    {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
    PrimitiveTriple (superNeighborFirst W f g) (superNeighborSecond W g)
      (neighborDenominator f g) := by
  apply primitiveTriple_of_no_common_irreducible (pow_ne_zero 2 hden)
  intro p hp _hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpG : p ∣ g :=
    dvd_of_dvd_C_mul_sq hprime (pow_ne_zero 2 (super_a₃_ne_zero W)) hpSecond
  have hpF : p ∣ f :=
    (dvd_add_right (hpG.mul_left X)).mp (hprime.dvd_of_dvd_pow hpDen)
  exact hp.not_isUnit (hfg.isUnit_of_dvd' hpF hpG)

private lemma superNeighborFirst_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (superNeighborFirst W r.num r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C (W.a₄ ^ 2) +
        RatFunc.C (W.a₃ ^ 2) * (RatFunc.X + r)) /
          (RatFunc.X + r) ^ 2 := by
  refine algebraMap_div_neighborDenominator r ?_
  simp only [superNeighborFirst, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, algebraMap_num_eq]
  ring

private lemma superNeighborSecond_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (superNeighborSecond W r.denom) /
        algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      RatFunc.C (W.a₃ ^ 2) / (RatFunc.X + r) ^ 2 := by
  refine algebraMap_div_neighborDenominator r ?_
  rw [superNeighborSecond, map_mul, RatFunc.algebraMap_C, map_pow, map_pow, mul_comm]

private lemma super_neighbor_plus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + RatFunc.C W.a₃ * s =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
    (hdiff : RatFunc.X + r ≠ 0) :
    (s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X =
      ((RatFunc.X * r + RatFunc.C W.a₄) * (RatFunc.X + r) +
        RatFunc.C W.a₃ * s) / (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X +
          RatFunc.C W.a₃ * s := by
    calc
      s ^ 2 = (s ^ 2 + RatFunc.C W.a₃ * s) +
          RatFunc.C W.a₃ * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero]
  ring

private lemma super_neighbor_minus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + RatFunc.C W.a₃ * s =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X =
      ((RatFunc.X * r + RatFunc.C W.a₄) * (RatFunc.X + r) +
        RatFunc.C W.a₃ * s + RatFunc.C (W.a₃ ^ 2)) /
          (RatFunc.X + r) ^ 2 := by
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  rw [super_neighbor_plus W (s := s + RatFunc.C W.a₃)
    (by linear_combination heq + (RatFunc.C W.a₃ * s + RatFunc.C W.a₃ ^ 2) * htwo) hdiff, map_pow]
  ring

private lemma super_neighbor_pair_product [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + RatFunc.C W.a₃ * s =
      r ^ 3 + RatFunc.C W.a₄ * r +
        RatFunc.X ^ 3 + RatFunc.C W.a₄ * RatFunc.X)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) *
      (((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C (W.a₄ ^ 2) +
        RatFunc.C (W.a₃ ^ 2) * (RatFunc.X + r)) /
          (RatFunc.X + r) ^ 2 := by
  rw [super_neighbor_plus W heq hdiff, super_neighbor_minus W heq hdiff]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  have hformula := super_product_formula RatFunc.X r 1
    (RatFunc.C W.a₃) (RatFunc.C W.a₄) s (by
      linear_combination heq + (r ^ 3 + RatFunc.C W.a₄ * r + RatFunc.X ^ 3 +
        RatFunc.C W.a₄ * RatFunc.X) * htwo)
  simp only [map_pow] at ⊢
  simp only [mul_one, one_pow] at hformula
  field_simp [hdiff]
  linear_combination hformula

private lemma super_neighbor_pair_sum [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) +
      (((s + RatFunc.C W.a₃) / (r - RatFunc.X)) ^ 2 + r + RatFunc.X) =
      RatFunc.C (W.a₃ ^ 2) / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff']
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero,
    ← map_pow]

private lemma super_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] [W.IsElliptic]
    {x y : RatFunc F} (hxy : (superTwist W).toAffine.Nonsingular x y)
    (hxQ : x ≠ RatFunc.X)
    (hdegree : x.denom.natDegree < x.num.natDegree)
    (hdegreeMinus :
      ((superTwist W).toAffine.addX x RatFunc.X ((superTwist W).toAffine.slope x RatFunc.X
        ((superTwist W).toAffine.negY x y) 0)).denom.natDegree <
      ((superTwist W).toAffine.addX x RatFunc.X ((superTwist W).toAffine.slope x RatFunc.X
        ((superTwist W).toAffine.negY x y) 0)).num.natDegree)
    (hdegreePlus :
      ((superTwist W).toAffine.addX x RatFunc.X
        ((superTwist W).toAffine.slope x RatFunc.X y 0)).denom.natDegree <
      ((superTwist W).toAffine.addX x RatFunc.X
        ((superTwist W).toAffine.slope x RatFunc.X y 0)).num.natDegree) :
    ((superTwist W).toAffine.addX x RatFunc.X ((superTwist W).toAffine.slope x RatFunc.X
        ((superTwist W).toAffine.negY x y) 0)).num.natDegree +
      ((superTwist W).toAffine.addX x RatFunc.X
        ((superTwist W).toAffine.slope x RatFunc.X y 0)).num.natDegree =
      2 * x.num.natDegree + 2 := by
  have hplus : (superTwist W).toAffine.addX x RatFunc.X
      ((superTwist W).toAffine.slope x RatFunc.X y 0) =
        (y / (x - RatFunc.X)) ^ 2 + x + RatFunc.X := by
    rw [(superTwist W).toAffine.slope_of_X_ne hxQ]
    simp only [WeierstrassCurve.Affine.addX, superTwist, zero_mul,
      add_zero, sub_eq_add_neg, CharTwo.neg_eq]
  have hminus : (superTwist W).toAffine.addX x RatFunc.X
      ((superTwist W).toAffine.slope x RatFunc.X ((superTwist W).toAffine.negY x y) 0) =
        ((y + RatFunc.C W.a₃) / (x - RatFunc.X)) ^ 2 + x + RatFunc.X := by
    rw [(superTwist W).toAffine.slope_of_X_ne hxQ]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      superTwist, zero_mul, add_zero, sub_eq_add_neg,
      CharTwo.neg_eq]
  have hdiff : RatFunc.X + x ≠ 0 := by
    intro hzero
    apply hxQ
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
  refine num_natDegree_add_of_neighbors hdiff hdegreeMinus hdegreePlus
    (superNeighborFirst_natDegree W
      (RatFunc.num_ne_zero (ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree)
    (superNeighbor_primitive W (RatFunc.isCoprime_num_denom _)
      (neighborPolynomial_ne_zero _ hdiff)) ?_ ?_
  · rw [superNeighborFirst_ratio, hplus, hminus]
    exact (super_neighbor_pair_product W (super_coordinates_equation W hxy) hdiff).symm
  · rw [superNeighborSecond_ratio, hplus, hminus]
    exact (super_neighbor_pair_sum W hdiff).symm

private lemma superQ_y_ne_negY [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (0 : RatFunc F) ≠ (superTwist W).toAffine.negY RatFunc.X 0 := by
  simp only [WeierstrassCurve.Affine.negY, superTwist, zero_mul, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  intro hzero
  apply super_a₃_ne_zero W
  apply RatFunc.C_injective
  simpa using hzero.symm

private def superDoubleNumerator (W : WeierstrassCurve F) : F[X] :=
  X ^ 4 + C (W.a₄ ^ 2)

private def superDoubleDenominator (W : WeierstrassCurve F) : F[X] :=
  C (W.a₃ ^ 2)

private lemma superX_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (superTwist W).toAffine.addX RatFunc.X RatFunc.X
        ((superTwist W).toAffine.slope RatFunc.X RatFunc.X 0 0) =
      algebraMap F[X] (RatFunc F) (superDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (superDoubleDenominator W) := by
  rw [(superTwist W).toAffine.slope_of_Y_ne rfl (superQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    superTwist, superDoubleNumerator, superDoubleDenominator, map_add,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, zero_mul, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  have haC : RatFunc.C W.a₃ ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr (super_a₃_ne_zero W)
  field_simp [haC]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private lemma superDoubleNumerator_natDegree (W : WeierstrassCurve F) :
    (superDoubleNumerator W).natDegree = 4 := by
  unfold superDoubleNumerator
  compute_degree
  norm_num

private lemma superDoubleDenominator_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    superDoubleDenominator W ≠ 0 := by
  exact Polynomial.C_ne_zero.mpr (pow_ne_zero 2 (super_a₃_ne_zero W))

private lemma superDouble_coprime [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    IsCoprime (superDoubleNumerator W) (superDoubleDenominator W) := by
  have ha2 : W.a₃ ^ 2 ≠ 0 := pow_ne_zero 2 (super_a₃_ne_zero W)
  refine ⟨0, C (W.a₃ ^ 2)⁻¹, ?_⟩
  simp only [zero_mul, zero_add, superDoubleDenominator]
  rw [← C_mul, inv_mul_cancel₀ ha2, C_1]

private lemma super_num_natDegree_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (superDoubleNumerator W) /
        algebraMap F[X] (RatFunc F) (superDoubleDenominator W))).natDegree = 4 := by
  rw [ManinTwist.natDegree_num_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := superDoubleNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (superDoubleDenominator_ne_zero W) (superDouble_coprime W)]
  exact superDoubleNumerator_natDegree W

private lemma supersingular_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  refine degreeData_of_twist (fun x ↦ x)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superPZero_equation W))
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (superQ_equation W))
    superPZeroX_ne_QX (superQ_y_ne_negY W) (by simp) ?_ (fun _ _ _ h _ ↦ super_num_degree W h)
    (super_generic_neighbor_degree_identity W) (num_natDegree_X_pow _) ?_
  · rw [superX_doubleQ W, super_num_natDegree_doubleQ W]
  · rw [superX_negPZero_add_Q W, num_natDegree_superMinusOneRat W]

/-- **Manin degree data for the characteristic-two normal forms.** Let $F$ be a finite field of
characteristic $2$ with $q$ elements, let $W$ be a Weierstrass curve over $F$ with nonzero
discriminant that is in one of the two characteristic-two normal forms
$y^2 + xy = x^3 + a_2 x^2 + a_6$ (that is, $a_1 = 1$ and $a_3 = a_4 = 0$) or
$y^2 + a_3 y = x^3 + a_4 x + a_6$ (that is, $a_1 = a_2 = 0$), and let $N$ be the number of
points of $W$ over $F$, including the point at infinity. Then there is Manin degree data for
$(q, N)$: a function $d : \mathbb{Z} \to \mathbb{N}$ with $d(0) = q$, $d(-1) = N$,
$d(n - 1) + d(n + 1) = 2 d(n) + 2$ for every integer $n$, and no integer $n$ with
$d(n) = d(n + 1) = 0$. -/
theorem manin_degree_data_of_isCharTwoNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  by_cases hF : Nat.card F = 2
  · exact manin_degree_data_of_card_eq_two hF W
  · by_cases hF' : Nat.card F = 4
    · exact manin_degree_data_of_card_eq_four hF' W
    · cases ‹W.IsCharTwoNF› with
      | of_j_ne_zero => exact ordinary_degree_computation W
      | of_j_eq_zero => exact supersingular_degree_computation W

/-- **Hasse bound for the characteristic-two normal forms.** Let $F$ be a finite field of
characteristic $2$ with $q$ elements and let $W$ be a Weierstrass curve over $F$ with nonzero
discriminant that is in one of the two characteristic-two normal forms
$y^2 + xy = x^3 + a_2 x^2 + a_6$ (that is, $a_1 = 1$ and $a_3 = a_4 = 0$) or
$y^2 + a_3 y = x^3 + a_4 x + a_6$ (that is, $a_1 = a_2 = 0$). If $N$ is the number of points of
$W$ over $F$, including the point at infinity, then $(q + 1 - N)^2 \le 4q$. -/
theorem hasse_bound_of_isCharTwoNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) :=
  (Classical.choice (manin_degree_data_of_isCharTwoNF W)).hasse_bound

/-- **Hasse bound for the ordinary characteristic-two normal form.** Let $F$ be a finite field of
characteristic $2$ with $q$ elements and let $W$ be a Weierstrass curve
$y^2 + xy = x^3 + a_2 x^2 + a_6$ over $F$ (that is, $a_1 = 1$ and $a_3 = a_4 = 0$) with nonzero
discriminant. If $N$ is the number of points of $W$ over $F$, including the point at infinity,
then $(q + 1 - N)^2 \le 4q$. -/
theorem hasse_bound_of_isCharTwoJNeZeroNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) := by
  let _ : W.IsCharTwoNF := .of_j_ne_zero
  exact hasse_bound_of_isCharTwoNF W

/-- **Hasse bound for the supersingular characteristic-two normal form.** Let $F$ be a finite
field of characteristic $2$ with $q$ elements and let $W$ be a Weierstrass curve
$y^2 + a_3 y = x^3 + a_4 x + a_6$ over $F$ (that is, $a_1 = a_2 = 0$) with nonzero discriminant.
If $N$ is the number of points of $W$ over $F$, including the point at infinity, then
$(q + 1 - N)^2 \le 4q$. -/
theorem hasse_bound_of_isCharTwoJEqZeroNF [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    (((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤
      4 * (Nat.card F : ℤ)) := by
  let _ : W.IsCharTwoNF := .of_j_eq_zero
  exact hasse_bound_of_isCharTwoNF W

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

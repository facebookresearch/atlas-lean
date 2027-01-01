/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Extracting coefficients from polynomial multiples of binomial series -/

@[expose] public section

namespace PowerSeries

/-- For rational `r`, the formal expansion of `(1-2X)^r` with constant coefficient one:
its coefficient of degree `n` is `(-2)^n` times the generalized binomial coefficient `r choose n`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §2, p. 261,
https://ajc.maths.uq.edu.au/v81.p257. -/
noncomputable def twoBinomialPower (r : ℚ) : PowerSeries ℚ := rescale (-2) (binomialSeries ℚ r)

private theorem coeff_twoPower (r : ℚ) (n : ℕ) :
    coeff n (twoBinomialPower r) = (-2) ^ n * Ring.choose r n := by
  simp [twoBinomialPower, coeff_rescale, smul_eq_mul]

private theorem choose_step (r : ℚ) (n : ℕ) :
    (n + 1 : ℚ) * Ring.choose r (n + 1) = (r - n) * Ring.choose r n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right]
  simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, smul_eq_mul, pow_one, pow_zero, nsmul_eq_mul, mul_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  have h' : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

/-- For rational `r` and any natural degree `n`, consecutive coefficients `cₙ` of
`(1-2X)^r` satisfy `(n+1)cₙ₊₁ = 2(n-r)cₙ`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §2, p. 261,
https://ajc.maths.uq.edu.au/v81.p257; recurrence derived here from the binomial coefficients. -/
theorem coeff_twoBinomialPower_succ (r : ℚ) (n : ℕ) :
    (n + 1 : ℚ) * coeff (n+1) (twoBinomialPower r) =
      2 * (n - r) * coeff n (twoBinomialPower r) := by
  rw [coeff_twoPower, coeff_twoPower, pow_succ]
  linear_combination (-2) ^ n * (-2) * choose_step r n

/-- For rational `r` and degree `n`, coefficients of adjacent binomial powers satisfy
`r [Xⁿ](1-2X)^(r-1) = (r-n) [Xⁿ](1-2X)^r`, also at `r=0` or `n=0`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §2, p. 261,
https://ajc.maths.uq.edu.au/v81.p257; contiguous relation derived here. -/
theorem coeff_twoBinomialPower_lower (r : ℚ) (n : ℕ) :
    r * coeff n (twoBinomialPower (r-1)) = (r-n) * coeff n (twoBinomialPower r) := by
  have h := Ring.choose_smul_choose r (n := n + 1) (k := 1) (by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add_one, Ring.choose_one_right,
    Nat.add_sub_cancel, Nat.cast_zero, zero_add] at h
  rw [coeff_twoPower, coeff_twoPower]
  linear_combination (-2) ^ n * (choose_step r n - h)

/-- For every natural degree `n`, the coefficient of `(1-2X)^(-1/2)` is the central
binomial coefficient `choose (2n) n` divided by `2^n` in `ℚ`.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §2,
pp. 261–262, https://ajc.maths.uq.edu.au/v81.p257. -/
theorem coeff_twoBinomialPower_neg_half (n : ℕ) :
    coeff n (twoBinomialPower (-(1/2))) = n.centralBinom / (2 : ℚ)^n := by
  induction n with
  | zero => simp [coeff_twoPower]
  | succ n ih =>
    have hc := coeff_twoBinomialPower_succ (-(1/2)) n
    rw [ih] at hc
    have hb : ((n : ℚ)+1) * (n+1).centralBinom = 2*(2*(n : ℚ)+1)*n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    have hp : (2 : ℚ)^n ≠ 0 := by positivity
    have ht : (n : ℚ)+1 ≠ 0 := by positivity
    apply (eq_div_iff (by positivity)).2
    apply mul_left_cancel₀ ht
    field_simp at hc
    linear_combination 2 * hc - hb

/-- A list of integer coefficients, in increasing degree, evaluated by Horner's rule in a ring.
The empty list has value zero; prepending `z` sends `P(x)` to `z+xP(x)`.

Sources: Horner's rule; Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021),
§2, https://ajc.maths.uq.edu.au/v81.p257 (polynomial numerators). -/
def intNumerator {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | z :: zs => z + x * intNumerator x zs

/-- Coefficient extraction by finite differences. With integer numerator coefficients in
increasing degree and values `b j` at exponents `r+j`, the empty numerator contributes zero.
Prepending `z` adds `z b₀` to half the difference between the tail at `b` and its shift.

Sources: derived here from `(1-2X)^(r+1) = (1-2X)(1-2X)^r`; Fuchs, Gittenberger and
Mansouri, Australas. J. Combin. 81 (2021), §2, https://ajc.maths.uq.edu.au/v81.p257. -/
def numeratorDifferences : List ℤ → (ℕ → ℚ) → ℚ
  | [], _ => 0
  | z :: zs, b => z * b 0 +
      (numeratorDifferences zs b - numeratorDifferences zs (fun j => b (j+1))) / 2

private theorem twoPower_add_one (r : ℚ) :
    twoBinomialPower (r + 1) = (1 - 2 * X) * twoBinomialPower r := by
  have hone : binomialSeries ℚ (1 : ℚ) = 1 + X := by
    simpa using (binomialSeries_nat (R := ℚ) (A := ℚ) 1)
  rw [twoBinomialPower, binomialSeries_add, hone, map_mul, map_add, map_one, rescale_X]
  change _ = (1 - 2 * X) * rescale (-2) (binomialSeries ℚ r)
  simp only [map_neg, map_ofNat]
  ring

/-- For every integer polynomial numerator `P` in increasing coefficient order, rational
exponent `r` and degree `n`, the coefficient of `P(X)(1-2X)^r` is obtained by the finite
difference rule applied to the degree-`n` coefficients at the shifted exponents `r+j`.

Sources: derived here in the setting of Fuchs, Gittenberger and Mansouri, Australas.
J. Combin. 81 (2021), §2, pp. 261–262, https://ajc.maths.uq.edu.au/v81.p257. -/
theorem coeff_intNumerator_mul_twoBinomialPower (p : List ℤ) (r : ℚ) (n : ℕ) :
    coeff n (intNumerator X p * twoBinomialPower r) =
      numeratorDifferences p (fun j => coeff n (twoBinomialPower (r+j))) := by
  induction p generalizing r with
  | nil => simp [intNumerator, numeratorDifferences]
  | cons z zs ih =>
    have iden : (2 : PowerSeries ℚ) * (X * intNumerator X zs * twoBinomialPower r) =
        intNumerator X zs * twoBinomialPower r - intNumerator X zs * twoBinomialPower (r+1) := by
      rw [twoPower_add_one]
      ring
    have h := congrArg (coeff (R := ℚ) n) iden
    simp only [coeff_ofNat_mul, map_sub, ih] at h
    simp only [intNumerator, add_mul, map_add, coeff_intCast_mul, numeratorDifferences,
      Nat.cast_zero, add_zero]
    simp only [Nat.cast_add_one, add_right_comm r 1, ← add_assoc] at *
    linarith

end PowerSeries

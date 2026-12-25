/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Adegoke's generalized Bernstein and Simons identities

We implement the moment transform of Corollary 3, Equation (41), on the two sides of
Equation (51). The moments are characterized by their Gamma recurrences. On polynomials
these recurrences express the integration-by-parts identity for the symmetric weight
$(1-Y^2)^{(v-1)/2}$, without needing endpoint regularity. The same moments transfer Simons's
polynomial identity (Equation (61)), derived by shifted Legendre reflection, to Proposition 7.
For natural `n` and real `v > -1`, evaluating the Bernstein form at two gives
Theorem 17's first weighted alternating sum.
Applying the moments to $(1-(1+X))^n=(-X)^n$ gives Corollary 1.
The alternating expansion of Equation (43) gives Theorem 13 by the same moment transform.
The even-index sum of Corollary 2 follows by evaluating the Bernstein form at zero.
For the odd-index sum, set the second index of equation (14) to one and scale by $2^n$.
For Equation (28), the transform also gives Equation (38) when the left exponents
have the parity of their indices on the summation interval and `-1 < v.re`.
Theorem 19's even-index identity (Equation (56)) compares two binomial expansions and
integrates against a sine power. The odd cosine moments vanish.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, pp. 1–24: Corollary 2, equations (16) and (17) (p. 7);
  Theorem 11, part 2, equation (38) (p. 13), using Lemma 1 (equations (10) and (11));
  Corollary 3; Theorem 13, equation (44) (p. 16);
  Theorem 15, equation (50) (p. 17); Theorem 17, first identity (p. 18);
  Theorem 19, equation (56) (p. 20); and Proposition 7, equation (62) (p. 23).
  https://math.colgate.edu/~integers/aa19/aa19.pdf.
  For real $v > -1$, the alternating identity of Corollary 3 (p. 15) is the case
  `p = q = id` of equation (38).
  Corollary 1 is equation (15) (p. 7).
* I. Gradshteyn and I. Ryzhik, *Table of Integrals, Series, and Products*, 7th edition,
  Elsevier, 2007, entry 3.621.5 (the beta integral credited in Adegoke's Lemma 1).
* Adegoke, Theorem 17, second identity (p. 19): evaluating equation (44) at $x = 2$
  corresponds to evaluating the Bernstein form (50) at $x = 1/2$ and multiplying by $2^n$.
-/

namespace MetaMathlibExt

open Finset Polynomial
open Complex (Gamma)

/-- The normalized moment of $(1+Y)^k$, with half-parameter `t = v / 2`. -/
private noncomputable def shiftedMoment (t : ℂ) (k : ℕ) : ℂ :=
  Gamma (2 * ((k : ℂ) + t) + 1) * Gamma (t + 1) /
    (2 ^ k * Gamma ((k : ℂ) + t + 1) * Gamma ((k : ℂ) + 2 * t + 1))

/-- The normalized moment of $Y^{2j}$, with half-parameter `t = v / 2`. -/
private noncomputable def evenMoment (t : ℂ) (j : ℕ) : ℂ :=
  ((2 * j).factorial : ℂ) * Gamma (t + 1) /
    (2 ^ (2 * j) * (j.factorial : ℂ) * Gamma ((j : ℂ) + t + 1))

private lemma shiftedGamma_ne (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (k : ℕ) :
    Gamma ((k : ℂ) + t + 1) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma shiftedMoment_eq (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (k : ℕ) :
    (1 : ℂ) / 2 ^ k * gammaBinom (2 * (k : ℂ) + 2 * t) ((2 * (k : ℂ) + 2 * t) / 2) *
      (gammaBinom ((k : ℂ) + 2 * t) t)⁻¹ = shiftedMoment t k := by
  have h : Gamma ((k : ℂ) + 2 * t + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp [Complex.add_re, Complex.mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [gammaBinom, gammaBinom, shiftedMoment,
    show (2 * (k : ℂ) + 2 * t) / 2 = k + t by ring,
    show 2 * (k : ℂ) + 2 * t - (k + t) = k + t by ring,
    show (k : ℂ) + 2 * t - t = k + t by ring,
    show 2 * (k : ℂ) + 2 * t + 1 = 2 * (k + t) + 1 by ring, inv_div]
  field_simp [shiftedGamma_ne t ht k, h]

private lemma evenMoment_eq (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (j : ℕ) :
    (1 : ℂ) / 2 ^ (2 * j) * ((2 * j).choose j : ℂ) *
      (gammaBinom ((2 * (j : ℂ) + 2 * t) / 2) j)⁻¹ = evenMoment t j := by
  rw [inv_gammaBinom, evenMoment, Nat.cast_choose ℂ (by omega : j ≤ 2 * j),
    show 2 * j - j = j by omega,
    show (2 * (j : ℂ) + 2 * t) / 2 = j + t by ring,
    show (j : ℂ) + t - j = t by ring, Complex.Gamma_nat_eq_factorial]
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj, shiftedGamma_ne t ht j]

private lemma shiftedMoment_zero (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) :
    shiftedMoment t 0 = 1 := by
  have h : Gamma (2 * t + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp [Complex.add_re, Complex.mul_re]
    linarith
  have ht' : Gamma (t + 1) ≠ 0 := by simpa using shiftedGamma_ne t ht 0
  simp [shiftedMoment, h, ht', mul_comm (Gamma (t + 1)) (Gamma (2 * t + 1))]

private lemma evenMoment_zero (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) : evenMoment t 0 = 1 := by
  have ht' : Gamma (t + 1) ≠ 0 := by simpa using shiftedGamma_ne t ht 0
  simp [evenMoment, ht']

private lemma gamma_step (z : ℂ) (hz : 0 < z.re) : Gamma (z + 1) = z * Gamma z :=
  Complex.Gamma_add_one z (fun h ↦ by simp [h] at hz)

private lemma shiftedMoment_succ (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (k : ℕ) :
    ((k : ℂ) + 2 * t + 1) * shiftedMoment t (k + 1) =
      (2 * ((k : ℂ) + t) + 1) * shiftedMoment t k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h₁ : 0 < (2 * ((k : ℂ) + t) + 1).re := by
    simp [Complex.add_re, Complex.mul_re]
    linarith
  have h₂ : 0 < ((k : ℂ) + t + 1).re := by
    simp [Complex.add_re]
    linarith
  have h₃ : 0 < ((k : ℂ) + 2 * t + 1).re := by
    simp [Complex.add_re, Complex.mul_re]
    linarith
  have h₄ : 0 < (2 * ((k : ℂ) + t) + 1 + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    exact add_pos h₁ zero_lt_one
  unfold shiftedMoment
  rw [Nat.cast_succ, pow_succ,
    show 2 * ((k : ℂ) + 1 + t) + 1 = 2 * (k + t) + 1 + 1 + 1 by ring,
    show (k : ℂ) + 1 + t + 1 = k + t + 1 + 1 by ring,
    show (k : ℂ) + 1 + 2 * t + 1 = k + 2 * t + 1 + 1 by ring,
    gamma_step _ h₄, gamma_step _ h₁, gamma_step _ h₂, gamma_step _ h₃]
  have hn₂ : (k : ℂ) + t + 1 ≠ 0 := fun h ↦ by simp [h] at h₂
  have hn₃ : (k : ℂ) + 2 * t + 1 ≠ 0 := fun h ↦ by simp [h] at h₃
  field_simp [hn₂, hn₃, Complex.Gamma_ne_zero_of_re_pos h₂, Complex.Gamma_ne_zero_of_re_pos h₃]
  ring

private lemma evenMoment_succ (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (j : ℕ) :
    (2 * (j : ℂ) + 2 * t + 2) * evenMoment t (j + 1) =
      (2 * (j : ℂ) + 1) * evenMoment t j := by
  have h : 0 < ((j : ℂ) + t + 1).re := by
    simp [Complex.add_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn : (j : ℂ) + t + 1 ≠ 0 := fun hz ↦ by simp [hz] at h
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [evenMoment, evenMoment, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ (2 * j), Nat.factorial_succ j,
    pow_succ, pow_succ (2 : ℂ) (2 * j), Nat.cast_succ,
    show (j : ℂ) + 1 + t + 1 = j + t + 1 + 1 by ring, gamma_step _ h]
  push_cast
  field_simp [hn, hj, shiftedGamma_ne t ht j]
  ring

/-- Moments of monomials; the odd moments vanish by symmetry. -/
private noncomputable def monomialMoment (t : ℂ) (m : ℕ) : ℂ :=
  if m % 2 = 0 then evenMoment t (m / 2) else 0

private lemma monomialMoment_even (t : ℂ) (j : ℕ) :
    monomialMoment t (2 * j) = evenMoment t j := by
  unfold monomialMoment
  rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]

private lemma monomialMoment_odd (t : ℂ) (j : ℕ) : monomialMoment t (2 * j + 1) = 0 := by
  exact ite_eq_right (by omega)

private lemma monomialMoment_step (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (m : ℕ) :
    ((m : ℂ) + 2 * t + 2) * monomialMoment t (m + 2) =
      ((m : ℂ) + 1) * monomialMoment t m := by
  by_cases hm : m % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, monomialMoment_even, monomialMoment_even]
    push_cast
    exact evenMoment_succ t ht j
  · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
    rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, monomialMoment_odd, monomialMoment_odd]
    simp

/-- Apply the monomial moments to the coefficients of a polynomial and sum. -/
private noncomputable def moment (t : ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := p.sum fun m c ↦ c * monomialMoment t m
  map_add' p q := p.sum_add_index q _ (by simp) (by simp [add_mul])
  map_smul' c p := by
    change (c • p).sum _ = c • p.sum _
    rw [Polynomial.sum_smul_index p c _ (by simp), Polynomial.smul_sum]
    congr 1
    funext m a
    simp [smul_eq_mul, mul_assoc]

private lemma moment_C_mul (t c : ℂ) (p : ℂ[X]) :
    moment t (C c * p) = c * moment t p := by
  simpa [smul_eq_C_mul, smul_eq_mul] using (moment t).map_smul c p

private lemma moment_monomial (t c : ℂ) (m : ℕ) :
    moment t (monomial m c) = c * monomialMoment t m := by
  change (monomial m c).sum (fun n a ↦ a * monomialMoment t n) = _
  rw [sum_monomial_index]; simp

private lemma moment_X_pow (t : ℂ) (m : ℕ) : moment t (X ^ m) = monomialMoment t m := by
  simpa only [← C_mul_X_pow_eq_monomial, map_one, one_mul] using moment_monomial t 1 m

-- The moment recurrence is the integration-by-parts identity on monomials.
private lemma moment_derivative (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (p : ℂ[X]) :
    moment t ((1 - X ^ 2) * p.derivative) = (2 * t + 1) * moment t (X * p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul,
      show (1 - X ^ 2) * (C c * derivative (X ^ m)) =
        C c * ((1 - X ^ 2) * derivative (X ^ m)) by ring,
      show (X : ℂ[X]) * (C c * X ^ m) = C c * (X * X ^ m) by ring, moment_C_mul, moment_C_mul]
    suffices h : moment t ((1 - X ^ 2) * derivative (X ^ m)) =
        (2 * t + 1) * moment t (X * X ^ m) by rw [h]; ring
    cases m with
    | zero =>
      rw [pow_zero, derivative_one, mul_zero, map_zero, mul_one,
        ← pow_one (X : ℂ[X]), moment_X_pow, monomialMoment_odd t 0, mul_zero]
    | succ m =>
      rw [derivative_X_pow_succ, show (1 - X ^ 2) * (C ((m : ℂ) + 1) * X ^ m) =
        C ((m : ℂ) + 1) * (X ^ m - X ^ (m + 2)) by rw [pow_add]; ring,
        moment_C_mul, map_sub, ← pow_succ' (X : ℂ[X]) (m + 1), moment_X_pow, moment_X_pow]
      linear_combination -(monomialMoment_step t ht m)

private lemma moment_one_add_X_pow (t : ℂ) (ht : -(1 / 2 : ℝ) < t.re) (k : ℕ) :
    moment t ((1 + X) ^ k) = shiftedMoment t k := by
  have h0 : moment t (1 : ℂ[X]) = 1 := by
    rw [← pow_zero (X : ℂ[X]), moment_X_pow]
    exact evenMoment_zero t ht
  induction k with
  | zero => rw [pow_zero, h0, shiftedMoment_zero t ht]
  | succ k ih =>
    have hstep : ((k : ℂ) + 2 * t + 1) * moment t ((1 + X) ^ (k + 1)) =
        (2 * (k : ℂ) + 2 * t + 1) * moment t ((1 + X) ^ k) := by
      cases k with
      | zero =>
        rw [Nat.zero_add, pow_one, pow_zero, map_add, h0,
          ← pow_one (X : ℂ[X]), moment_X_pow, monomialMoment_odd t 0, add_zero]
        simp
      | succ k =>
        have h := moment_derivative t ht ((1 + X) ^ (k + 1))
        rw [derivative_pow_succ, derivative_add, derivative_one, derivative_X, zero_add, mul_one,
          show (1 - X ^ 2) * (C ((k : ℂ) + 1) * (1 + X) ^ k) =
            C ((k : ℂ) + 1) * (C 2 * (1 + X) ^ (k + 1) - (1 + X) ^ (k + 2)) by
              rw [pow_succ (1 + X) (k + 1), pow_succ (1 + X) k]; simp only [map_ofNat]; ring,
          show (X : ℂ[X]) * (1 + X) ^ (k + 1) = (1 + X) ^ (k + 2) - (1 + X) ^ (k + 1) by
            rw [pow_succ (1 + X) (k + 1)]; ring,
          moment_C_mul, map_sub, moment_C_mul, map_sub] at h
        push_cast
        linear_combination -h
    have hn : (k : ℂ) + 2 * t + 1 ≠ 0 := by
      intro hz
      have hpos : 0 < ((k : ℂ) + 2 * t + 1).re := by
        simp [Complex.add_re, Complex.mul_re]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      simp [hz] at hpos
    apply mul_left_cancel₀ hn
    rw [hstep, ih, shiftedMoment_succ t ht k]
    ring

private lemma sum_even_moments (t : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ range (n + 1), f m * monomialMoment t m =
      ∑ j ∈ range (n / 2 + 1), f (2 * j) * evenMoment t j := by
  induction n with
  | zero => simp [monomialMoment]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hn : n % 2 = 0
    · have h : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [show (n + 1) / 2 = n / 2 by omega, h, monomialMoment_odd, mul_zero, add_zero]
    · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hdiv, sum_range_succ _ (n / 2 + 1),
        show n + 1 = 2 * (n / 2 + 1) by omega, monomialMoment_even]

private lemma moment_binomial_mul (t a b : ℂ) (p q : ℂ[X]) (n : ℕ) :
    moment t ((C a * p + C b) ^ n * q) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * a ^ k * b ^ (n - k) * moment t (p ^ k * q) := by
  rw [add_pow, sum_mul, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast,
    show C (a ^ k) * p ^ k * C (b ^ (n - k)) * C (n.choose k : ℂ) * q =
      C ((n.choose k : ℂ) * a ^ k * b ^ (n - k)) * (p ^ k * q) by simp only [map_mul]; ring,
    moment_C_mul]

private lemma moment_binomial (t a b : ℂ) (p : ℂ[X]) (n : ℕ) :
    moment t ((C a * p + C b) ^ n) =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * a ^ k * b ^ (n - k) * moment t (p ^ k) := by
  simpa only [mul_one] using moment_binomial_mul t a b p 1 n

/-- **One-parameter generalization of Knuth's old sum.** For every natural number $n$ and every
real number $v > -1$,
$$
\sum_{k=0}^{n} \frac{(-1)^k \binom{n}{k}}{2^k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
$$
equals $\binom{n}{n/2} 2^{-n} \binom{(n+v)/2}{v/2}^{-1}$ if $n$ is even and $0$ if $n$ is odd.
Here $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex arguments, which at natural arguments is the ordinary binomial coefficient.

This is equation (15) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 1 (`integers-2026-A19-cor-1`). -/
public theorem knuth_old_sum_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ k *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ =
      if Even n then
        (n.choose (n / 2) : ℂ) / 2 ^ n * (gammaBinom ((n + v) / 2) (v / 2))⁻¹
      else 0 := by
  let t : ℂ := (v : ℂ) / 2
  have ht : -(1 / 2 : ℝ) < t.re := by
    dsimp [t]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hv' : (v : ℂ) = 2 * t := by dsimp [t]; ring
  -- The alternating binomial expansion of (1 - (1 + X))^n is just (-X)^n.
  have hpoly : C (-1) * (1 + X : ℂ[X]) + C 1 = C (-1) * X := by
    simp only [map_neg, map_one]
    ring
  have h := congrArg (fun p : ℂ[X] ↦ moment t (p ^ n)) hpoly
  simp only [moment_binomial, moment_one_add_X_pow t ht, one_pow, mul_one] at h
  rw [mul_pow, ← map_pow, moment_C_mul, moment_X_pow] at h
  rw [hv']
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * t) / 2 = t by ring, ← shiftedMoment_eq t ht k]
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  · by_cases hn : Even n
    · rw [ite_eq_left hn]
      obtain ⟨j, hj⟩ := hn
      rw [show n = 2 * j by omega, show 2 * j / 2 = j by omega,
        monomialMoment_even, pow_mul, neg_one_sq, one_pow, one_mul]
      have hcomp : gammaBinom ((2 * (j : ℂ) + 2 * t) / 2) j =
          gammaBinom (((2 * j : ℕ) + 2 * t) / 2) (2 * t / 2) := by
        rw [show ((2 * (j : ℂ) + 2 * t) / 2) = j + t by ring,
          show (((2 * j : ℕ) + 2 * t) / 2 : ℂ) = j + t by push_cast; ring,
          show 2 * t / 2 = t by ring, gammaBinom, gammaBinom,
          show (j : ℂ) + t - j = t by ring, show (j : ℂ) + t - t = j by ring, mul_comm]
      rw [← evenMoment_eq t ht j, hcomp]
      ring
    · rw [ite_eq_right hn]
      have hmod : n % 2 ≠ 0 := fun hm ↦ hn (Nat.even_iff.mpr hm)
      rw [show n = 2 * (n / 2) + 1 by omega, monomialMoment_odd, mul_zero]

/-- **Two-parameter generalization of Knuth's old sum.** For all natural numbers $m$ and $n$ and
every real number $v > -1$,
$$
\sum_{k=0}^{n} \frac{(-1)^k \binom{n}{k}}{2^{k+m}} \binom{2k+2m+v}{(2k+2m+v)/2}
\binom{k+m+v}{v/2}^{-1}
$$
equals, if $n$ is even,
$$
\sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m}{2k}}{2^{n+2k}} \binom{2k+n}{(2k+n)/2}
\binom{(2k+n+v)/2}{(2k+n)/2}^{-1}
$$
and, if $n$ is odd,
$$
-\sum_{k=1}^{\lfloor (m+1)/2 \rfloor} \frac{\binom{m}{2k-1}}{2^{n+2k-1}}
\binom{2k+n-1}{(2k+n-1)/2} \binom{(2k+n-1+v)/2}{(2k+n-1)/2}^{-1}.
$$
Here $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex arguments, which at natural arguments is the ordinary binomial coefficient.

This is equation (14) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 2 (`integers-2026-A19-thm-2`). -/
public theorem knuth_old_sum_gammaBinom_shift (m n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ (k + m) *
          gammaBinom (2 * k + 2 * m + v) ((2 * k + 2 * m + v) / 2) *
          (gammaBinom (k + m + v) (v / 2))⁻¹ =
      if Even n then
        ∑ k ∈ range (m / 2 + 1),
          (m.choose (2 * k) : ℂ) / 2 ^ (n + 2 * k) *
            gammaBinom (2 * k + n) ((2 * k + n) / 2) *
            (gammaBinom ((2 * k + n + v) / 2) ((2 * k + n) / 2))⁻¹
      else
        -∑ k ∈ Icc 1 ((m + 1) / 2),
          (m.choose (2 * k - 1) : ℂ) / 2 ^ (n + 2 * k - 1) *
            gammaBinom (2 * k + n - 1) ((2 * k + n - 1) / 2) *
            (gammaBinom ((2 * k + n - 1 + v) / 2) ((2 * k + n - 1) / 2))⁻¹ := by
  let t : ℂ := (v : ℂ) / 2
  have ht : -(1 / 2 : ℝ) < t.re := by
    dsimp [t]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hv' : (v : ℂ) = 2 * t := by dsimp [t]; ring
  -- The two binomial expansions use the bases `1 + X` and `X`, respectively.
  have hpoly : ((C (-1) * (1 + X) + C 1) ^ n * (1 + X) ^ m : ℂ[X]) =
      C ((-1 : ℂ) ^ n) * ((C 1 * X + C 1) ^ m * X ^ n) := by
    rw [show (C (-1) * (1 + X) + C 1 : ℂ[X]) = C (-1) * X by simp [mul_add],
      mul_pow, ← map_pow]
    simp only [map_one, one_mul]
    ring
  have h := congrArg (moment t) hpoly
  simp only [moment_binomial_mul, moment_C_mul, ← pow_add, moment_one_add_X_pow t ht,
    moment_X_pow, one_pow, mul_one] at h
  have hweight (d : ℕ) (hd : d % 2 = 0) :
      monomialMoment t d = 1 / 2 ^ d * gammaBinom d ((d : ℂ) / 2) *
        (gammaBinom (((d : ℂ) + 2 * t) / 2) ((d : ℂ) / 2))⁻¹ := by
    obtain ⟨j, rfl⟩ : ∃ j, d = 2 * j := ⟨d / 2, by omega⟩
    rw [monomialMoment_even, ← evenMoment_eq t ht j,
      show ((↑(2 * j) : ℂ) / 2) = j by push_cast; ring, gammaBinom_natCast]
    push_cast
    rfl
  rw [hv']
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * t) / 2 = t by ring, ← shiftedMoment_eq t ht (k + m)]
    push_cast
    rw [show 2 * ((k : ℂ) + m) + 2 * t = 2 * k + 2 * m + 2 * t by ring]
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  -- A monomial survives exactly when its degree `k + n` is even.
  let s : Finset ℕ := (range (m + 1)).filter fun k ↦ k % 2 = n % 2
  have hsum : (∑ k ∈ s, (m.choose k : ℂ) * monomialMoment t (k + n)) =
      ∑ k ∈ range (m + 1), (m.choose k : ℂ) * monomialMoment t (k + n) := by
    apply sum_subset (filter_subset _ _)
    intro k hk hks
    simp only [mem_filter, hk, true_and] at hks
    rw [show k + n = 2 * ((k + n) / 2) + 1 by omega, monomialMoment_odd, mul_zero]
  rw [← hsum]
  by_cases hn : Even n
  · have hn₂ : n % 2 = 0 := by obtain ⟨j, hj⟩ := hn; omega
    rw [ite_eq_left hn, hn.neg_one_pow, one_mul]
    symm
    refine sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s, mem_filter, mem_range] at hk ⊢
      omega
    · intro i _ j _ hij
      omega
    · intro k hk
      simp only [s, mem_filter, mem_range] at hk
      exact ⟨k / 2, mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [hweight (2 * k + n) (by omega), Nat.add_comm n (2 * k)]
      push_cast
      simp only [div_eq_mul_inv, one_mul, mul_assoc]
  · have hn₂ : n % 2 = 1 := by
      by_contra! hne
      exact hn ⟨n / 2, by omega⟩
    have hn' : Odd n := ⟨n / 2, by omega⟩
    rw [ite_eq_right hn, hn'.neg_one_pow, neg_one_mul]
    congr 1
    symm
    refine sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s, mem_filter, mem_range, mem_Icc] at hk ⊢
      omega
    · intro i hi j hj hij
      simp only [mem_Icc] at hi hj
      omega
    · intro k hk
      simp only [s, mem_filter, mem_range] at hk
      exact ⟨(k + 1) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk₁ := (mem_Icc.mp hk).1
      have hdeg : 2 * k - 1 + n = n + 2 * k - 1 := by omega
      have hcast : (↑(n + 2 * k - 1) : ℂ) = 2 * (k : ℂ) + n - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n + 2 * k)]
        push_cast
        ring
      rw [hdeg, hweight (n + 2 * k - 1) (by omega), hcast]
      simp only [div_eq_mul_inv, one_mul, mul_assoc]

/-- **Generalized central binomial polynomial identity, Bernstein form.** Let $\binom{a}{b}$
denote the generalized binomial coefficient $\Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$. For every
natural number $n$, every real $v > -1$ and every complex $x$,
$$\sum_{k=0}^{n} \binom{n}{k} 2^{-k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1} (1-x)^k
x^{n-k} = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{-2k} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1} (1-x)^{2k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 15 (`integers-2026-A19-thm-15`). -/
public theorem knuth_poly_gammaBinom_mul_pow (n : ℕ) (v : ℝ) (hv : -1 < v) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ * (1 - x) ^ k * x ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ * (1 - x) ^ (2 * k) := by
  let t : ℂ := (v : ℂ) / 2
  have ht : -(1 / 2 : ℝ) < t.re := by
    dsimp [t]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hv' : (v : ℂ) = 2 * t := by dsimp [t]; ring
  have hpoly : C (1 - x) * (1 + X : ℂ[X]) + C x = C (1 - x) * X + C 1 := by
    rw [mul_add, mul_one, add_right_comm, ← map_add, sub_add_cancel]
    ac_rfl
  have h := congrArg (fun p : ℂ[X] ↦ moment t (p ^ n)) hpoly
  simp only [moment_binomial, moment_one_add_X_pow t ht, moment_X_pow, one_pow, mul_one] at h
  rw [sum_even_moments] at h
  rw [hv']
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * t) / 2 = t by ring, ← shiftedMoment_eq t ht k]
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [← evenMoment_eq t ht k]
    ring

/-- **Generalized central binomial polynomial identity, alternating form.** Let $\binom{a}{b}$
denote the generalized binomial coefficient $\Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$. For every
natural number $n$, every real $v > -1$ and every complex $x$,
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} 2^{-k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
(1-x)^{n-k} = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{-2k} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1} x^{n-2k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 13 (`integers-2026-A19-thm-13`). -/
public theorem knuth_poly_gammaBinom_one_sub_pow (n : ℕ) (v : ℝ) (hv : -1 < v)
    (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ * (1 - x) ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ * x ^ (n - 2 * k) := by
  let t : ℂ := (v : ℂ) / 2
  have ht : -(1 / 2 : ℝ) < t.re := by
    dsimp [t]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hv' : (v : ℂ) = 2 * t := by dsimp [t]; ring
  -- Expand the same shifted polynomial in two ways (Adegoke, Equation (43)).
  have hpoly : C (1 : ℂ) * (1 + X) + C (x - 1) = C (1 : ℂ) * X + C x := by
    simp only [map_one, one_mul]
    calc
      1 + X + C (x - 1) = X + (C 1 + C (x - 1)) := by rw [map_one]; ac_rfl
      _ = _ := by rw [← map_add, show 1 + (x - 1) = x by ring]
  have h := congrArg (fun p : ℂ[X] ↦ moment t (p ^ n)) hpoly
  simp only [moment_binomial, moment_one_add_X_pow t ht, moment_X_pow, one_pow, mul_one] at h
  rw [sum_even_moments] at h
  rw [hv']
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * t) / 2 = t by ring, ← shiftedMoment_eq t ht k,
      show x - 1 = (-1) * (1 - x) by ring, mul_pow]
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [← evenMoment_eq t ht k]
    ring

/-- **One-parameter extension of the alternating sum of $\binom{n}{k} 2^{n-2k} \binom{2k}{k}$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. For every natural number $n$ and every real
number $v > -1$, the following identity holds in $\mathbb{C}$:
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2^n}{2^{2k}} \binom{2k+v}{(2k+v)/2}
\binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 17 (`integers-2026-A19-thm-17`). -/
public theorem sum_neg_one_pow_choose_two_pow_gammaBinom (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ k * (n.choose k : ℂ) * 2 ^ n / 2 ^ (2 * k) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ := by
  have h := knuth_poly_gammaBinom_mul_pow n v hv (2 : ℂ)
  rw [show (1 : ℂ) - 2 = -1 by norm_num] at h
  simp only [pow_mul (-1 : ℂ) 2, neg_one_sq, one_pow, mul_one] at h
  refine (sum_congr rfl fun k hk ↦ ?_).trans h
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hpow : (2 : ℂ) ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow, Nat.mul_comm 2 k, pow_mul, pow_two]
  have hnz : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hnz]

/-- **Even-index binomial sum with inverse generalized binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}
= \frac{1}{2^n} \binom{2n+v}{(2n+v)/2} \binom{n+v}{v/2}^{-1}.
$$

This is equation (16) of the source, the case $n = 0$ of its two-parameter identity (14), whose
parameter $m$ is called $n$ here.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 2 (`integers-2026-A19-cor-2`). -/
public theorem sum_choose_two_mul_inv_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ =
      1 / 2 ^ n * gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹ := by
  have h := knuth_poly_gammaBinom_mul_pow n v hv 0
  simp only [sub_zero, one_pow, mul_one] at h
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))] at h
  · simpa only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one] using h.symm
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hk)) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]

/-- **Binomial transform of generalized central binomial ratios.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{n} \binom{n}{k} \frac{1}{2^k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{2^n}{2^{4k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}.
$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 17 (`integers-2026-A19-thm-17`). -/
public theorem sum_choose_two_pow_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * 2 ^ n / 2 ^ (4 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ := by
  have h := congrArg (fun z : ℂ => 2 ^ n * z) (knuth_poly_gammaBinom_mul_pow n v hv (1 / 2))
  simp only [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, mul_sum] at h
  refine (sum_congr rfl fun k hk => ?_).trans (h.trans (sum_congr rfl fun k _ => ?_))
  · have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_assoc _ ((1 / 2 : ℂ) ^ k), ← pow_add, Nat.add_sub_cancel' hkn,
      mul_left_comm _ _ ((1 / 2 : ℂ) ^ n), ← mul_pow,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]
  · rw [show 4 * k = 2 * k + 2 * k by omega, pow_add (2 : ℂ), div_pow, one_pow]
    simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
    ac_rfl

private noncomputable def simonsCoeff (n k : ℕ) : ℂ := (n.choose k : ℂ) * ((n + k).choose k : ℂ)

-- Simons's polynomial identity (Adegoke, Equation (61)) is shifted Legendre reflection at `-X`.
private lemma simons_polynomial (n : ℕ) :
    ∑ k ∈ range (n + 1), C ((-1) ^ (n - k) * simonsCoeff n k) * (1 + X : ℂ[X]) ^ k =
      ∑ k ∈ range (n + 1), C (simonsCoeff n k) * X ^ k := by
  have h := (shiftedLegendre_eval_symm n (-X : ℂ[X])).symm
  simp only [sub_neg_eq_add, shiftedLegendre, map_sum, map_mul, map_pow, aeval_X,
    map_neg, map_one, map_natCast, Nat.choose_symm_add (a := n), mul_sum] at h
  have cancel_sign (k : ℕ) : (-1 : ℂ[X]) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have sign : (-1 : ℂ[X]) ^ n * (-1) ^ k = (-1) ^ (n - k) := by
      calc
        _ = (-1 : ℂ[X]) ^ (n - k + k) * (-1) ^ k := by rw [Nat.sub_add_cancel hkn]
        _ = _ := by rw [pow_add, mul_assoc, cancel_sign, mul_one]
    simp only [simonsCoeff, map_mul, map_pow, map_neg, map_one, C_eq_natCast, ← mul_assoc]
    rw [sign]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul (X : ℂ[X]), mul_pow]
    simp only [simonsCoeff, map_mul, C_eq_natCast]
    rw [show (-1 : ℂ[X]) ^ k * (n.choose k : ℂ[X]) * ((n + k).choose k : ℂ[X]) *
          ((-1) ^ k * X ^ k) = (-1) ^ k * (-1) ^ k * ((n.choose k : ℂ[X]) *
            ((n + k).choose k : ℂ[X])) * X ^ k by ring, cancel_sign, one_mul]

/-- **Simons-type identity for generalized central binomial coefficients.** Let $\binom{a}{b}$
denote the generalized binomial coefficient $\Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$. For every
natural number $n$ and every real $v > -1$,
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} 2^{-k} \binom{n+k}{k} \binom{2k+v}{(2k+v)/2}
\binom{k+v}{v/2}^{-1} = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{-2k} \binom{n+2k}{2k}
\binom{2k}{k} \binom{(2k+v)/2}{v/2}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 7 (`integers-2026-A19-prop-7`). -/
public theorem simons_sum_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ k * ((n + k).choose k : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((n + 2 * k).choose (2 * k) : ℂ) *
          ((2 * k).choose k : ℂ) * (gammaBinom ((2 * k + v) / 2) (v / 2))⁻¹ := by
  let t : ℂ := (v : ℂ) / 2
  have ht : -(1 / 2 : ℝ) < t.re := by
    dsimp [t]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hv' : (v : ℂ) = 2 * t := by dsimp [t]; ring
  have h := congrArg (moment t) (simons_polynomial n)
  simp only [map_sum, moment_C_mul, moment_one_add_X_pow t ht, moment_X_pow] at h
  rw [sum_even_moments] at h
  rw [hv']
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [show (2 * t) / 2 = t by ring, ← shiftedMoment_eq t ht k, simonsCoeff]
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [← evenMoment_eq t ht k, show (2 * (k : ℂ) + 2 * t) / 2 = (k : ℂ) + t by ring]
    have hs : gammaBinom ((k : ℂ) + t) k = gammaBinom ((k : ℂ) + t) t := by
      unfold gammaBinom
      rw [show (k : ℂ) + t - k = t by ring, show (k : ℂ) + t - t = k by ring, mul_comm]
    rw [hs, simonsCoeff, show (2 * t) / 2 = t by ring]
    ring

/-- **Central binomial sums from a polynomial identity: left exponents even at even indices.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$. Let $s, n, m, r$ be natural numbers, let $f, g$ be
complex-valued functions and $p, q$ natural-number-valued functions on the natural numbers, and
suppose that for every complex $t$,
$$
\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}.
$$
Suppose also that $p(2j)$ is even whenever $s \le 2j \le n$, and $p(2j+1)$ is odd whenever
$s \le 2j+1 \le n$. Then for every complex $v$ with $\operatorname{Re} v > -1$,
$$
\sum_{k=m}^{r} \frac{(-1)^{q(k)} g(k)}{2^{q(k)}} \binom{2q(k)+v}{(2q(k)+v)/2}
\binom{q(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (s+1)/2 \rfloor}^{\lfloor n/2 \rfloor} \frac{(-1)^{p(2k)} f(2k)}{2^{p(2k)}}
\binom{p(2k)}{p(2k)/2} \binom{(p(2k)+v)/2}{v/2}^{-1}.
$$

This is equation (38) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 2 (`integers-2026-A19-thm-11`). -/
public theorem sum_gammaBinom_of_binomial_poly_identity_p_even (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hp_even : ∀ j, 2 * j ∈ Icc s n → Even (p (2 * j)))
    (hp_odd : ∀ j, 2 * j + 1 ∈ Icc s n → Odd (p (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc m r,
        g k * (-1) ^ q k / 2 ^ q k * gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom (q k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((s + 1) / 2) (n / 2),
        (-1) ^ p (2 * k) * f (2 * k) / 2 ^ p (2 * k) *
          gammaBinom (p (2 * k)) ((p (2 * k) : ℂ) / 2) *
          (gammaBinom ((p (2 * k) + v) / 2) (v / 2))⁻¹ := by
  let t : ℂ := v / 2
  have ht : -(1 / 2 : ℝ) < t.re := by
    dsimp [t]
    rw [Complex.div_ofNat_re]
    linarith
  have hv' : v = 2 * t := by dsimp [t]; ring
  have hpoly : ∑ k ∈ Icc m r, C (g k * (-1) ^ q k) * (1 + X : ℂ[X]) ^ q k =
      ∑ k ∈ Icc s n, C ((-1) ^ p k * f k) * (X : ℂ[X]) ^ p k := by
    refine Polynomial.funext fun z => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    have hz := (hP (-(1 + z))).symm
    rw [show 1 + -(1 + z) = -z by ring, show -(1 + z) = (-1) * (1 + z) by ring,
      show -z = (-1) * z by ring] at hz
    simp only [mul_pow] at hz
    refine Eq.trans ?_ (hz.trans ?_) <;> exact sum_congr rfl fun _ _ => by ring
  have h := congrArg (moment t) hpoly
  simp only [map_sum, moment_C_mul, moment_one_add_X_pow t ht, moment_X_pow] at h
  rw [hv']
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun k _ => ?_
    rw [show (2 * t) / 2 = t by ring, ← shiftedMoment_eq t ht (q k)]
    simp only [div_eq_mul_inv, one_mul]
    ac_rfl
  · let e : Finset ℕ := (Icc s n).filter (fun k => k % 2 = 0)
    have hdrop : ∑ k ∈ e, (-1) ^ p k * f k * monomialMoment t (p k) =
        ∑ k ∈ Icc s n, (-1) ^ p k * f k * monomialMoment t (p k) := by
      apply sum_subset (filter_subset _ _)
      intro k hk hke
      have hk' : k = 2 * (k / 2) + 1 := by
        simp only [mem_filter, hk, true_and] at hke
        omega
      have hp := hp_odd (k / 2) (hk' ▸ hk)
      rw [← hk'] at hp
      obtain ⟨j, hj⟩ := hp
      have hj' : p k = 2 * j + 1 := by omega
      rw [hj', monomialMoment_odd, mul_zero]
    rw [← hdrop]
    symm
    refine sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [e, mem_filter, mem_Icc] at hk ⊢
      omega
    · intro i _ j _ hij
      omega
    · intro k hk
      simp only [e, mem_filter, mem_Icc] at hk
      exact ⟨k / 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      obtain ⟨j, hj⟩ := hp_even k (mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega,
        by have := (mem_Icc.mp hk).2; omega⟩)
      have hj' : p (2 * k) = 2 * j := by omega
      rw [hj', monomialMoment_even, ← evenMoment_eq t ht j]
      have hsymm : gammaBinom (((2 * j : ℕ) + 2 * t) / 2) t =
          gammaBinom ((2 * (j : ℂ) + 2 * t) / 2) j := by
        rw [show (((2 * j : ℕ) + 2 * t) / 2 : ℂ) = (j : ℂ) + t by push_cast; ring,
          show (2 * (j : ℂ) + 2 * t) / 2 = j + t by ring, gammaBinom, gammaBinom,
          show (j : ℂ) + t - t = j by ring, show (j : ℂ) + t - j = t by ring, mul_comm]
      rw [show ((2 * j : ℕ) : ℂ) / 2 = j by push_cast; ring,
        show (2 * t) / 2 = t by ring, gammaBinom_natCast, hsymm]
      ring

/-- **Alternating companion of a generalized-binomial sum from a polynomial identity in $1+t$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. Let $s, n, m, r$ be natural numbers and let
$f, g \colon \mathbb{N} \to \mathbb{C}$ satisfy
$$\sum_{k=s}^{n} f(k)\,(1+t)^k = \sum_{k=m}^{r} g(k)\, t^k \quad \text{for all } t \in \mathbb{C}.$$
Then for every real number $v > -1$,
$$\sum_{k=m}^{r} g(k)\, \frac{(-1)^k}{2^k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=\lfloor (s+1)/2 \rfloor}^{\lfloor n/2 \rfloor} \frac{f(2k)}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{v/2}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 3 (`integers-2026-A19-cor-3`). -/
public theorem sum_neg_one_pow_gammaBinom_of_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ k = ∑ k ∈ Icc m r, g k * t ^ k)
    (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ Icc m r,
        g k * (-1) ^ k / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((s + 1) / 2) (n / 2),
        f (2 * k) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) (v / 2))⁻¹ := by
  have h := sum_gammaBinom_of_binomial_poly_identity_p_even s n m r f g id id hP
    (fun j _ ↦ even_two_mul j) (fun j _ ↦ odd_two_mul_add_one j) v (by simpa using hv)
  refine h.trans (sum_congr rfl fun k _ ↦ ?_)
  dsimp only [id]
  rw [(even_two_mul k).neg_one_pow, show ((2 * k : ℕ) : ℂ) / 2 = k by push_cast; ring,
    gammaBinom_natCast]
  push_cast
  ring

/-- **Odd-index binomial sum with inverse generalized binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=1}^{\lceil n/2 \rceil} \binom{n}{2k-1} \frac{2^n}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}
= \frac{1}{2} \binom{2n+v+2}{(2n+v+2)/2} \binom{n+v+1}{v/2}^{-1} -
\binom{2n+v}{(2n+v)/2} \binom{n+v}{v/2}^{-1}.
$$

This is equation (17) of the source, the case $n = 1$ of its two-parameter identity (14), whose
parameter $m$ is called $n$ here.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 2 (`integers-2026-A19-cor-2`). -/
public theorem sum_choose_two_mul_sub_one_inv_gammaBinom (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℂ) * 2 ^ n / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ =
      1 / 2 * gammaBinom (2 * n + v + 2) ((2 * n + v + 2) / 2) *
          (gammaBinom (n + v + 1) (v / 2))⁻¹ -
        gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹ := by
  let a := gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹
  let b := gammaBinom (2 * n + v + 2) ((2 * n + v + 2) / 2) *
    (gammaBinom (n + v + 1) (v / 2))⁻¹
  let s := ∑ k ∈ Icc 1 ((n + 1) / 2),
    (n.choose (2 * k - 1) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
      (gammaBinom ((2 * k + v) / 2) k)⁻¹
  have hs : a / (2 : ℂ) ^ n - b / 2 ^ (n + 1) = -s := by
    have h := knuth_old_sum_gammaBinom_shift n 1 v hv
    rw [ite_eq_right (by decide : ¬ Even (1 : ℕ)), show (1 + 1 : ℕ) = 2 by decide,
      sum_range_succ, sum_range_one] at h
    refine Eq.trans ?_ (h.trans ?_)
    · dsimp only [a, b]
      norm_num
      rw [show (2 : ℂ) + 2 * n + v = 2 * n + v + 2 by ring,
        show (1 : ℂ) + n + v = n + v + 1 by ring, Nat.add_comm 1 n]
      ring
    · dsimp only [s]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show (1 + 2 * k - 1 : ℕ) = 2 * k by omega, Nat.cast_one,
        show 2 * (k : ℂ) + 1 - 1 = 2 * k by ring,
        show 2 * (k : ℂ) / 2 = k by ring,
        show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
        gammaBinom_natCast]
  calc
    _ = (2 : ℂ) ^ n * s := by
      dsimp only [s]
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    _ = b / 2 - a := by
      have h₂ : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [← neg_neg s, ← hs, pow_succ]
      field_simp
      ring
    _ = _ := by dsimp only [a, b]; ring

namespace even_index_gamma_binomial

open MeasureTheory

private noncomputable def wholeAngleMoment (m : ℕ) (v : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..Real.pi, (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v

-- Compare the two binomial expansions before integrating against the sine weight.
private lemma moment_sum (n : ℕ) (v : ℂ) (hv : -1 < v.re) :
    ∑ j ∈ range (2 * n + 1), ((2 * n).choose j : ℂ) * wholeAngleMoment (2 * n - j) (j + v) =
      ∑ j ∈ range (n + 1), (n.choose j : ℂ) * 2 ^ j * wholeAngleMoment j (j + v) := by
  have hint (m j : ℕ) : IntervalIntegrable
      (fun x : ℝ => (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ ((j : ℂ) + v)) volume 0 Real.pi := by
    apply intervalIntegrable_cos_pow_mul_sin_cpow
    rw [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold wholeAngleMoment
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hint (2 * n - j) j).const_mul _),
    ← intervalIntegral.integral_finsetSum (fun j _ => (hint j j).const_mul _)]
  apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
  intro x hx
  let s : ℂ := Real.sin x
  let c : ℂ := Real.cos x
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have hunit : s ^ 2 + c ^ 2 = 1 := by
    dsimp only [s, c]
    exact_mod_cast Real.sin_sq_add_cos_sq x
  have hpowers : (s + c) ^ (2 * n) = (2 * s * c + 1) ^ n := by
    rw [pow_mul]
    congr 1
    linear_combination hunit
  have h := congrArg (fun y : ℂ => y * s ^ v) hpowers
  rw [add_pow s c, add_pow (2 * s * c) 1] at h
  simp only [one_pow, mul_one, Finset.sum_mul, mul_pow] at h
  change (∑ j ∈ range (2 * n + 1), ((2 * n).choose j : ℂ) * (c ^ (2 * n - j) *
      s ^ ((j : ℂ) + v))) = ∑ j ∈ range (n + 1), (n.choose j : ℂ) * 2 ^ j *
        (c ^ j * s ^ ((j : ℂ) + v))
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h.trans (Finset.sum_congr rfl fun j _ => ?_))
  all_goals rw [Complex.cpow_add _ _ hs, Complex.cpow_natCast]; ring

private lemma sum_range_even (m : ℕ) (f : ℕ → ℂ) (hf : ∀ j ≤ m, j % 2 = 1 → f j = 0) :
    ∑ j ∈ range (m + 1), f j = ∑ k ∈ range (m / 2 + 1), f (2 * k) := by
  let s := (range (m + 1)).filter (fun j => j % 2 = 0)
  have h : ∑ j ∈ s, f j = ∑ j ∈ range (m + 1), f j := by
    apply Finset.sum_subset (filter_subset _ _)
    intro j hj hjs
    simp only [mem_filter, hj, true_and] at hjs
    exact hf j (by have := mem_range.mp hj; omega) (by omega)
  rw [← h]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [s, mem_filter, mem_range] at hj ⊢
    omega
  · intro i _ j _ e
    omega
  · intro j hj
    simp only [s, mem_filter, mem_range] at hj
    exact ⟨j / 2, mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

-- Apply the even case of the beta integral and absorb a common power of two.
private lemma scaled_moment (a b N : ℕ) (v : ℂ) (hv : -1 < v.re)
    (hN : 2 * a + 2 * b ≤ N) :
    (2 : ℂ) ^ ((N : ℂ) + v) * wholeAngleMoment (2 * a) (2 * (b : ℂ) + v) =
      (2 : ℂ) ^ (N - (2 * a + 2 * b)) * Real.pi * ((2 * a).choose a : ℂ) *
        gammaBinom (2 * (b : ℂ) + v) ((2 * (b : ℂ) + v) / 2) *
          (gammaBinom ((((2 * a : ℕ) : ℂ) + (2 * (b : ℂ) + v)) / 2) a)⁻¹ := by
  have hval : -1 < (2 * (b : ℂ) + v).re := by
    simp [Complex.add_re, Complex.mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have he : Even (2 * a) := ⟨a, by omega⟩
  have ha : ((2 * a : ℕ) : ℂ) / 2 = a := by push_cast; ring
  have hpow : (2 : ℂ) ^ ((N : ℂ) + v) *
      (2 : ℂ) ^ (-((2 * a : ℕ) : ℂ) - (2 * (b : ℂ) + v)) =
        (2 : ℂ) ^ (N - (2 * a + 2 * b)) := by
    rw [← Complex.cpow_add _ _ (by norm_num), ← Complex.cpow_natCast]
    congr 1
    rw [Nat.cast_sub hN]
    push_cast
    ring
  unfold wholeAngleMoment
  rw [integral_cos_pow_mul_sin_cpow (2 * a) _ hval, ite_eq_left he, ha, gammaBinom_natCast]
  simpa only [← mul_assoc] using congrArg
    (fun f : ℂ => f * Real.pi * ((2 * a).choose a : ℂ) *
      gammaBinom (2 * (b : ℂ) + v) ((2 * (b : ℂ) + v) / 2) *
        (gammaBinom ((((2 * a : ℕ) : ℂ) + (2 * (b : ℂ) + v)) / 2) a)⁻¹) hpow

private lemma odd_moment (m : ℕ) (z : ℂ) (hz : -1 < z.re) (ho : m % 2 = 1) :
    wholeAngleMoment m z = 0 := by
  have hne : ¬ Even m := by
    rintro ⟨i, hi⟩
    omega
  simp only [wholeAngleMoment, integral_cos_pow_mul_sin_cpow m z hz, ite_eq_right hne]

private lemma moment_sum_even (n : ℕ) (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℂ) *
        wholeAngleMoment (2 * (n - k)) (2 * (k : ℂ) + v) =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * 2 ^ (2 * k) *
        wholeAngleMoment (2 * k) (2 * (k : ℂ) + v) := by
  have hz (j : ℕ) : -1 < ((j : ℂ) + v).re := by
    rw [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL := sum_range_even (2 * n)
    (fun j => ((2 * n).choose j : ℂ) * wholeAngleMoment (2 * n - j) ((j : ℂ) + v)) (by
      intro j hj hjodd
      rw [odd_moment _ _ (hz j) (by omega), mul_zero])
  have hR := sum_range_even n
    (fun j => (n.choose j : ℂ) * 2 ^ j * wholeAngleMoment j ((j : ℂ) + v)) (by
      intro j _ hj
      rw [odd_moment _ _ (hz j) hj, mul_zero])
  have hhalf : 2 * n / 2 = n := by omega
  simpa only [hhalf, ← Nat.mul_sub, Nat.cast_mul, Nat.cast_ofNat] using
    hL.symm.trans ((moment_sum n v hv).trans hR)

end even_index_gamma_binomial

/-- **Even-index identity for generalized central binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{n} \binom{2n}{2k} \binom{2(n-k)}{n-k} \binom{2k+v}{(2k+v)/2}
\binom{(2n+v)/2}{n-k}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{2n-2k} \binom{2k}{k}
\binom{2k+v}{(2k+v)/2} \binom{(4k+v)/2}{k}^{-1}.
$$

This is equation (56) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 19 (`integers-2026-A19-thm-19`). -/
public theorem sum_choose_two_mul_gammaBinom_even (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        ((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * 2 ^ (2 * n - 2 * k) * ((2 * k).choose k : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom ((4 * k + v) / 2) k)⁻¹ := by
  have hv' : -1 < (v : ℂ).re := by simpa using hv
  let scale : ℂ := (2 : ℂ) ^ (((2 * n : ℕ) : ℂ) + (v : ℂ))
  let L (k : ℕ) : ℂ :=
    ((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹
  let R (k : ℕ) : ℂ :=
    (n.choose (2 * k) : ℂ) * 2 ^ (2 * n - 2 * k) * ((2 * k).choose k : ℂ) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom ((4 * k + v) / 2) k)⁻¹
  have hL (k : ℕ) (hk : k ∈ range (n + 1)) :
      scale * (((2 * n).choose (2 * k) : ℂ) *
          even_index_gamma_binomial.wholeAngleMoment (2 * (n - k)) (2 * (k : ℂ) + v)) =
        (Real.pi : ℂ) * L k := by
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have he : 2 * (n - k) + 2 * k = 2 * n := by omega
    have ha : ((n - k : ℕ) : ℂ) = (n : ℂ) - k := Nat.cast_sub hkn
    have htop : (((2 * (n - k) : ℕ) : ℂ) + (2 * (k : ℂ) + v)) / 2 =
        (2 * (n : ℂ) + v) / 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ha]
      ring
    have hm := even_index_gamma_binomial.scaled_moment (n - k) k (2 * n) (v : ℂ) hv' he.le
    rw [he, Nat.sub_self, pow_zero, one_mul, htop, ha] at hm
    let m := even_index_gamma_binomial.wholeAngleMoment (2 * (n - k)) (2 * (k : ℂ) + v)
    calc
      _ = ((2 * n).choose (2 * k) : ℂ) * (scale * m) := by dsimp only [m]; ring
      _ = _ := by dsimp only [scale, m, L]; rw [hm]; ring
  have hR (k : ℕ) (hk : k ∈ range (n / 2 + 1)) :
      scale * ((n.choose (2 * k) : ℂ) * 2 ^ (2 * k) *
          even_index_gamma_binomial.wholeAngleMoment (2 * k) (2 * (k : ℂ) + v)) =
        (Real.pi : ℂ) * R k := by
    have hbound : 2 * k + 2 * k ≤ 2 * n := by have := mem_range.mp hk; omega
    have htop : (((2 * k : ℕ) : ℂ) + (2 * (k : ℂ) + v)) / 2 =
        (4 * (k : ℂ) + v) / 2 := by push_cast; ring
    have hm := even_index_gamma_binomial.scaled_moment k k (2 * n) (v : ℂ) hv' hbound
    rw [htop] at hm
    have hp : (2 : ℂ) ^ (2 * k) * 2 ^ (2 * n - (2 * k + 2 * k)) = 2 ^ (2 * n - 2 * k) := by
      rw [← pow_add, show 2 * k + (2 * n - (2 * k + 2 * k)) = 2 * n - 2 * k by omega]
    let m := even_index_gamma_binomial.wholeAngleMoment (2 * k) (2 * (k : ℂ) + v)
    calc
      _ = (n.choose (2 * k) : ℂ) * 2 ^ (2 * k) * (scale * m) := by dsimp only [m]; ring
      _ = _ := by dsimp only [scale, m, R]; rw [hm, ← hp]; ring
  have h := congrArg (scale * ·) (even_index_gamma_binomial.moment_sum_even n (v : ℂ) hv')
  simp only [Finset.mul_sum] at h
  change (∑ k ∈ range (n + 1), L k) = ∑ k ∈ range (n / 2 + 1), R k
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun k hk => (hL k hk).symm).trans
    (h.trans (Finset.sum_congr rfl fun k hk => hR k hk))

end MetaMathlibExt

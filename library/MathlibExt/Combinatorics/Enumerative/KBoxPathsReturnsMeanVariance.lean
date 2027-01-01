/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.LinearCombination
import MathlibExt.RingTheory.PowerSeries.LagrangeBurmannCoefficient

/-!
# Counts, mean and variance of the number of returns of $k$-box paths

Evaluating the returns generating function at one and extracting its coefficients gives
the total count of paths of a given size. The same coefficient formula, after differentiating
the functional equation in the return-marking variable, gives the mean and variance of the
number of returns. The coefficient extraction uses the Lagrange–Bürmann formula for the
augmented Dyck generating function.
-/

namespace MetaMathlibExt

namespace kBoxPaths_returns_mean_variance

open PowerSeries SkewDyckStep

/-- The generating function of augmented $(k+1)$-Dyck paths, over `ℚ`. -/
private noncomputable abbrev dyckGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) (augmentedKDyckGF k)

private theorem dyckGF_eq {k : ℕ} (hk : 1 ≤ k) :
    dyckGF (k + 1) = 1 + PowerSeries.X * dyckGF (k + 1) ^ (k + 2) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (augmentedKDyckGF_eq hk)
  simpa [dyckGF] using h

private theorem constantCoeff_dyckGF {k : ℕ} (hk : 1 ≤ k) :
    constantCoeff (dyckGF (k + 1)) = 1 := by
  have h := congrArg constantCoeff (dyckGF_eq hk)
  simpa using h

private theorem coeff_one_add_X_pow (N n : ℕ) :
    coeff n ((1 + PowerSeries.X : PowerSeries ℚ) ^ N) = (N.choose n : ℚ) := by
  calc coeff n ((1 + PowerSeries.X : PowerSeries ℚ) ^ N)
      = coeff n (binomialSeries ℚ (N : ℚ)) := by rw [binomialSeries_nat]
    _ = Ring.choose (N : ℚ) n • (1 : ℚ) := binomialSeries_coeff _ _
    _ = (N.choose n : ℚ) := by simp [Ring.choose_natCast]

private theorem derivative_one_add_X_pow (m : ℕ) :
    derivative ((1 + PowerSeries.X : PowerSeries ℚ) ^ m) =
      C (m : ℚ) * (1 + PowerSeries.X) ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow]
    simp

private theorem subst_one_add_X_pow (A : PowerSeries ℚ) (hA : HasSubst A) (p : ℕ) :
    subst A ((1 + PowerSeries.X : PowerSeries ℚ) ^ p) = (1 + A) ^ p := by
  rw [subst_pow hA, subst_add hA, subst_X hA]
  rw [show (1 : PowerSeries ℚ) = C 1 by simp, subst_C]
  simp

/-- **Cleared Lagrange–Bürmann coefficient formula.** For $n \ge 1$, the coefficient of
$x^n$ in $G_{k+1}^m$ satisfies $n [x^n] G_{k+1}^m =
m \binom{(k+2)n + m - 1}{n - 1}$. -/
private theorem coeff_dyckGF_pow_mul {k m N : ℕ} (hk : 1 ≤ k) (hN : 0 < N) :
    (N : ℚ) * coeff N (dyckGF (k + 1) ^ m) =
      (m : ℚ) * (((k + 2) * N + m - 1).choose (N - 1) : ℚ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let A : PowerSeries ℚ := dyckGF (k + 1) - 1
  have hA0 : constantCoeff A = 0 := by
    simp [A, constantCoeff_dyckGF hk]
  have hsubstA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hone : (1 : PowerSeries ℚ) + A = dyckGF (k + 1) := by simp [A]
  have hfix : A = PowerSeries.X *
      subst A ((1 + PowerSeries.X : PowerSeries ℚ) ^ (k + 2)) := by
    rw [subst_one_add_X_pow A hsubstA, hone]
    rw [sub_eq_iff_eq_add]
    nth_rewrite 1 [dyckGF_eq hk]
    ring
  have hlag := fps_lagrange_burmann_coeff' A ((1 + PowerSeries.X : PowerSeries ℚ) ^ (k + 2))
    ((1 + PowerSeries.X : PowerSeries ℚ) ^ m) hfix N hN
  rw [subst_one_add_X_pow A hsubstA, hone, derivative_one_add_X_pow, ← pow_mul,
    mul_assoc, ← pow_add] at hlag
  have hexp : m - 1 + (k + 2) * N = (k + 2) * N + m - 1 := by omega
  rw [hexp, coeff_C_mul, coeff_one_add_X_pow] at hlag
  exact hlag

/-- For positive naturals `d` and `N` and rationals `c` and `m`, the formula
`c = m / d * C(d, N)` is equivalent to `N * c = m * C(d - 1, N - 1)`. -/
private theorem eq_div_mul_choose_iff {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {c m : ℚ} :
    c = m / d * d.choose N ↔ (N : ℚ) * c = m * (d - 1).choose (N - 1) := by
  have h := Nat.add_one_mul_choose_eq (d - 1) (N - 1)
  rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hN] at h
  rw [← mul_right_inj' (show (N : ℚ) ≠ 0 by positivity), mul_comm (N : ℚ) (m / d * _),
    mul_assoc, ← Nat.cast_mul, ← h, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- **Raney coefficient formula.** For $k, m \ge 1$, the coefficient of $x^N$ in
$G_{k+1}^m$ is $\frac{m}{(k+2)N + m} \binom{(k+2)N + m}{N}$. -/
private theorem coeff_dyckGF_pow {k m N : ℕ} (hk : 1 ≤ k) (hm : 0 < m) :
    coeff N (dyckGF (k + 1) ^ m) =
      (m : ℚ) / ((k + 2) * N + m : ℕ) * (((k + 2) * N + m).choose N : ℚ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_dyckGF hk, hm.ne']
  rw [eq_div_mul_choose_iff (by positivity) hN]
  exact coeff_dyckGF_pow_mul hk hN

/-! ### Differentiating the returns series in the return-marking variable -/

/-- The returns generating function over `ℚ[t]`. -/
private noncomputable abbrev returnGF (k : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) (kBoxReturnGF k)

/-- The augmented Dyck generating function over `ℚ[t]`, with constant coefficients. -/
private noncomputable abbrev dyckGFPoly (k : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.map Polynomial.C (dyckGF k)

/-- Coefficientwise differentiation in the polynomial variable. -/
private noncomputable def derivT (F : PowerSeries (Polynomial ℚ)) :
    PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => Polynomial.derivative (coeff n F)

private theorem coeff_derivT (F : PowerSeries (Polynomial ℚ)) (n : ℕ) :
    coeff n (derivT F) = Polynomial.derivative (coeff n F) := by
  simp [derivT]

private theorem derivT_add (F G : PowerSeries (Polynomial ℚ)) :
    derivT (F + G) = derivT F + derivT G := by
  ext n
  simp [coeff_derivT, Polynomial.derivative_add]

private theorem derivT_mul (F G : PowerSeries (Polynomial ℚ)) :
    derivT (F * G) = derivT F * G + F * derivT G := by
  apply PowerSeries.ext
  intro n
  have hL : coeff n (derivT (F * G)) =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.derivative (coeff i F * coeff (n - i) G) := by
    rw [coeff_derivT, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G),
      Polynomial.derivative_sum]
  have hR : coeff n (derivT F * G + F * derivT G) =
      ∑ i ∈ Finset.range (n + 1),
        (Polynomial.derivative (coeff i F) * coeff (n - i) G +
          coeff i F * Polynomial.derivative (coeff (n - i) G)) := by
    rw [map_add, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (derivT F) * coeff j G),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i F * coeff j (derivT G)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_derivT, coeff_derivT]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_mul]

private theorem derivT_sub (F G : PowerSeries (Polynomial ℚ)) :
    derivT (F - G) = derivT F - derivT G := by
  ext n
  simp [coeff_derivT, Polynomial.derivative_sub]

private theorem derivT_one : derivT (1 : PowerSeries (Polynomial ℚ)) = 0 := by
  ext n
  cases n with
  | zero => simp [coeff_derivT]
  | succ n => simp [coeff_derivT]

private theorem derivT_X : derivT (PowerSeries.X : PowerSeries (Polynomial ℚ)) = 0 := by
  ext n
  rw [coeff_derivT, coeff_X]
  by_cases hn : n = 1 <;> simp [hn]

private theorem derivT_C (p : Polynomial ℚ) :
    derivT (PowerSeries.C p : PowerSeries (Polynomial ℚ)) =
      PowerSeries.C (Polynomial.derivative p) := by
  ext n
  cases n with
  | zero => simp [coeff_derivT]
  | succ n => simp [coeff_derivT]

private theorem derivT_dyckGFPoly {k : ℕ} :
    derivT (dyckGFPoly k) = 0 := by
  ext n
  simp [coeff_derivT, dyckGFPoly]

private theorem derivT_pow_dyckGFPoly {k m : ℕ} :
    derivT (dyckGFPoly k ^ m) = 0 := by
  induction m with
  | zero => simp [derivT_one]
  | succ m ih => rw [pow_succ, derivT_mul, derivT_dyckGFPoly, ih]; simp

private theorem derivT_X_pow_dyckGFPoly {k m : ℕ} :
    derivT (PowerSeries.X * dyckGFPoly k ^ m : PowerSeries (Polynomial ℚ)) = 0 := by
  rw [derivT_mul, derivT_X, derivT_pow_dyckGFPoly]
  simp

private theorem derivT_t_mul {k m : ℕ} :
    derivT (PowerSeries.C (Polynomial.X : Polynomial ℚ) *
        (PowerSeries.X * dyckGFPoly k ^ m) : PowerSeries (Polynomial ℚ)) =
      PowerSeries.X * dyckGFPoly k ^ m := by
  rw [derivT_mul, derivT_X_pow_dyckGFPoly, derivT_C]
  simp [Polynomial.derivative_X]

/-- The returns functional equation over `ℚ[t]`. -/
private theorem returnGF_eq {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.X *
          dyckGFPoly (k + 1) ^ (k + 1)) * returnGF k =
      PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.X *
        dyckGFPoly (k + 1) ^ k := by
  have h := congrArg
    (PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) (kBoxReturnGF_eq hk)
  have hmap : PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ))
        (PowerSeries.map Polynomial.C (augmentedKDyckGF (k + 1))) =
      dyckGFPoly (k + 1) := by
    ext n
    simp [coeff_map, dyckGFPoly, dyckGF]
  simpa [returnGF, hmap] using h

/-- The first derivative of the returns equation, evaluated in the series variable. -/
private theorem derivT_returnGF_eq {k : ℕ} (hk : 1 ≤ k) :
    -(PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) * returnGF k +
        (1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.X *
          dyckGFPoly (k + 1) ^ (k + 1)) * derivT (returnGF k) =
      PowerSeries.X * dyckGFPoly (k + 1) ^ k := by
  have hH : derivT (1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) *
        PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1) :
        PowerSeries (Polynomial ℚ)) =
      -(PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) := by
    rw [derivT_sub, derivT_one, mul_assoc, derivT_t_mul, zero_sub]
  have hR : derivT (PowerSeries.C (Polynomial.X : Polynomial ℚ) *
        PowerSeries.X * dyckGFPoly (k + 1) ^ k : PowerSeries (Polynomial ℚ)) =
      PowerSeries.X * dyckGFPoly (k + 1) ^ k := by
    rw [mul_assoc]
    exact derivT_t_mul
  have h := congrArg derivT (returnGF_eq hk)
  nth_rewrite 1 [derivT_mul] at h
  rw [hH, hR] at h
  exact h

private theorem derivT_neg (F : PowerSeries (Polynomial ℚ)) :
    derivT (-F) = -derivT F := by
  ext n
  simp [coeff_derivT]

/-- The second derivative of the returns equation. -/
private theorem derivT_derivT_returnGF_eq {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.X *
          dyckGFPoly (k + 1) ^ (k + 1)) * derivT (derivT (returnGF k)) =
      2 * (PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) * derivT (returnGF k) := by
  have hH : derivT (1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) *
        PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1) :
        PowerSeries (Polynomial ℚ)) =
      -(PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) := by
    rw [derivT_sub, derivT_one, mul_assoc, derivT_t_mul, zero_sub]
  have e1 : derivT (-(PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) * returnGF k) =
      -(PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) * derivT (returnGF k) := by
    rw [derivT_mul, derivT_neg, derivT_X_pow_dyckGFPoly]
    simp
  have e2 : derivT ((1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) *
        PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) * derivT (returnGF k)) =
      -(PowerSeries.X * dyckGFPoly (k + 1) ^ (k + 1)) * derivT (returnGF k) +
        (1 - PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.X *
          dyckGFPoly (k + 1) ^ (k + 1)) * derivT (derivT (returnGF k)) := by
    rw [derivT_mul, hH]
  have h2 := congrArg derivT (derivT_returnGF_eq hk)
  rw [derivT_add, e1, e2, derivT_X_pow_dyckGFPoly] at h2
  linear_combination h2

/-- Evaluation at `t = 1`. -/
private abbrev ev1 : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 1

private theorem map_ev1_dyckGFPoly (k : ℕ) :
    PowerSeries.map ev1 (dyckGFPoly k) = dyckGF k := by
  ext n
  simp [coeff_map, dyckGFPoly]

private theorem map_ev1_C_X :
    PowerSeries.map ev1 (PowerSeries.C (Polynomial.X : Polynomial ℚ)) =
      (1 : PowerSeries ℚ) := by
  ext n
  simp [ev1]

private theorem mul_inv_dyckGF {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) * dyckGF (k + 1) = 1 := by
  have hG := dyckGF_eq hk
  have hpow : PowerSeries.X * dyckGF (k + 1) ^ (k + 2) =
      (PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) * dyckGF (k + 1) := by
    rw [pow_succ]
    ring
  rw [sub_mul, one_mul, ← hpow]
  linear_combination hG

/-- Let `k ≥ 1` and let `G` be the augmented `(k+1)`-Dyck generating function over `ℚ`. If
`(1 - X * G ^ (k + 1)) * F = R`, then `F = R * G`. -/
private theorem eq_mul_dyckGF_of_mul_eq {k : ℕ} (hk : 1 ≤ k) {F R : PowerSeries ℚ}
    (h : (1 - PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) * F = R) :
    F = R * dyckGF (k + 1) := by
  let u : (PowerSeries ℚ)ˣ := Units.mkOfMulEqOne (dyckGF (k + 1))
    (1 - PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) (mul_eq_one_symm (mul_inv_dyckGF hk))
  have h' : (↑(u⁻¹) : PowerSeries ℚ) * F = R := h
  exact (u.inv_mul_eq_iff_eq_mul.mp h').trans (mul_comm (dyckGF (k + 1)) R)

/-- The total-count series, evaluated at `t = 1`. -/
private theorem eval_returnGF {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.map ev1 (returnGF k) =
      PowerSeries.X * dyckGF (k + 1) ^ (k + 1) := by
  have eq0 := congrArg (PowerSeries.map ev1) (returnGF_eq hk)
  simp only [map_mul, map_sub, map_one, map_pow, map_ev1_C_X, one_mul,
    PowerSeries.map_X, map_ev1_dyckGFPoly] at eq0
  rw [eq_mul_dyckGF_of_mul_eq hk eq0]
  ring

/-- The first-moment series, evaluated at `t = 1`. -/
private theorem eval_derivT_returnGF {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.map ev1 (derivT (returnGF k)) =
      PowerSeries.X * dyckGF (k + 1) ^ (k + 2) := by
  have eq1 := congrArg (PowerSeries.map ev1) (derivT_returnGF_eq hk)
  simp only [map_mul, map_sub, map_one, map_pow, map_neg, map_ev1_C_X, one_mul,
    PowerSeries.map_X, map_ev1_dyckGFPoly, map_add] at eq1
  have hD1eq : (1 - PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) *
        PowerSeries.map ev1 (derivT (returnGF k)) =
      PowerSeries.X * dyckGF (k + 1) ^ k +
        (PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) *
          PowerSeries.map ev1 (returnGF k) := by
    linear_combination eq1
  rw [eq_mul_dyckGF_of_mul_eq hk hD1eq, eval_returnGF hk]
  linear_combination (-(PowerSeries.X * dyckGF (k + 1) ^ (k + 1))) * dyckGF_eq hk

/-- The falling-factorial-moment series, evaluated at `t = 1`. -/
private theorem eval_derivT_derivT_returnGF {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.map ev1 (derivT (derivT (returnGF k))) =
      2 * PowerSeries.X ^ 2 * dyckGF (k + 1) ^ (2 * k + 4) := by
  have eq2 := congrArg (PowerSeries.map ev1) (derivT_derivT_returnGF_eq hk)
  simp only [map_mul, map_sub, map_one, map_pow, map_ev1_C_X, one_mul, map_ofNat,
    PowerSeries.map_X, map_ev1_dyckGFPoly] at eq2
  rw [eq_mul_dyckGF_of_mul_eq hk eq2, eval_derivT_returnGF hk]
  ring

/-! ### Extracting the moments as coefficients -/

private theorem eval_derivative_X_pow (r : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative ((Polynomial.X : Polynomial ℚ) ^ r)) =
      (r : ℚ) := by
  rw [Polynomial.derivative_X_pow]
  simp

private theorem eval_derivative_derivative_X_pow (r : ℕ) :
    Polynomial.eval 1
        (Polynomial.derivative (Polynomial.derivative
          ((Polynomial.X : Polynomial ℚ) ^ r))) =
      (r : ℚ) * ((r : ℚ) - 1) := by
  cases r with
  | zero => simp
  | succ r =>
    cases r with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_X_pow, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X_pow]
      simp only [zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
      have e1 : m + 2 - 1 = m + 1 := by omega
      have e2 : m + 1 - 1 = m := by omega
      rw [e1, e2]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

private theorem coeff_returnGF (k n : ℕ) :
    coeff n (returnGF k) =
      if n = 0 then 0 else
        ∑ w ∈ kBoxPaths k n, (Polynomial.X : Polynomial ℚ) ^ skewReturns w := by
  by_cases hn : n = 0
  · simp [hn, returnGF, kBoxReturnGF]
  · simp only [hn, ite_false, returnGF, kBoxReturnGF, PowerSeries.coeff_map,
      PowerSeries.coeff_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_pow]
    simp

private theorem coeff_eval_returnGF (k N : ℕ) :
    coeff (N + 1) (PowerSeries.map ev1 (returnGF k)) =
      ((kBoxPaths k (N + 1)).card : ℚ) := by
  rw [coeff_map, coeff_returnGF]
  simp [ev1]

private theorem coeff_eval_derivT_returnGF (k N : ℕ) :
    coeff (N + 1) (PowerSeries.map ev1 (derivT (returnGF k))) =
      ∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ) := by
  rw [coeff_map, coeff_derivT, coeff_returnGF]
  simp [ev1, eval_derivative_X_pow]

private theorem coeff_eval_derivT_derivT_returnGF (k N : ℕ) :
    coeff (N + 1) (PowerSeries.map ev1 (derivT (derivT (returnGF k)))) =
      ∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ) * ((skewReturns w : ℚ) - 1) := by
  rw [coeff_map, coeff_derivT, coeff_derivT, coeff_returnGF]
  simp [ev1, eval_derivative_derivative_X_pow]

-- The total count is the return-marked series evaluated at one, before differentiation.
private theorem card_kBoxPaths_rat_succ {k N : ℕ} (hk : 1 ≤ k) :
    ((kBoxPaths k (N + 1)).card : ℚ) =
      ((k + 1 : ℕ) : ℚ) / (((k + 2) * (N + 1) - 1 : ℕ) : ℚ) *
        (((k + 2) * (N + 1) - 1).choose N : ℚ) := by
  have e : (k + 2) * N + (k + 1) = (k + 2) * (N + 1) - 1 := by rw [Nat.mul_succ]; rfl
  rw [← coeff_eval_returnGF, eval_returnGF hk, coeff_succ_X_mul, coeff_dyckGF_pow hk (by omega), e]

/-! ### Extracting exactly one return count -/

-- Keep the coefficients of a fixed power of the marking variable, as a series in size.
private noncomputable def markerSlice (j : ℕ) (F : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (coeff n F).coeff j

private theorem markerSlice_add (j : ℕ) (F H : PowerSeries (Polynomial ℚ)) :
    markerSlice j (F + H) = markerSlice j F + markerSlice j H := by
  ext n
  simp [markerSlice]

private theorem markerSlice_map_zero (A : PowerSeries ℚ) :
    markerSlice 0 (PowerSeries.map Polynomial.C A) = A := by
  ext n
  simp [markerSlice, coeff_map]

private theorem markerSlice_map_succ (A : PowerSeries ℚ) (j : ℕ) :
    markerSlice (j + 1) (PowerSeries.map Polynomial.C A) = 0 := by
  ext n
  simp [markerSlice, coeff_map]

private theorem markerSlice_map_mul (j : ℕ) (A : PowerSeries ℚ)
    (F : PowerSeries (Polynomial ℚ)) :
    markerSlice j (PowerSeries.map Polynomial.C A * F) = A * markerSlice j F := by
  ext n
  simp only [markerSlice, coeff_mk, coeff_mul, coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]

private theorem markerSlice_t_zero (F : PowerSeries (Polynomial ℚ)) :
    markerSlice 0 (PowerSeries.C (Polynomial.X : Polynomial ℚ) * F) = 0 := by
  ext n
  simp [markerSlice, coeff_C_mul]

private theorem markerSlice_t_succ (j : ℕ) (F : PowerSeries (Polynomial ℚ)) :
    markerSlice (j + 1) (PowerSeries.C (Polynomial.X : Polynomial ℚ) * F) = markerSlice j F := by
  ext n
  simp only [markerSlice, coeff_mk, coeff_C_mul, Polynomial.coeff_X_mul]

private theorem returnGF_step {k : ℕ} (hk : 1 ≤ k) :
    returnGF k = PowerSeries.C (Polynomial.X : Polynomial ℚ) *
      (PowerSeries.map Polynomial.C (PowerSeries.X * dyckGF (k + 1) ^ k) +
        PowerSeries.map Polynomial.C (PowerSeries.X * dyckGF (k + 1) ^ (k + 1)) * returnGF k) := by
  have h := returnGF_eq hk
  rw [sub_mul, one_mul] at h
  simp only [map_mul, map_pow, PowerSeries.map_X]
  linear_combination h

-- The coefficient recurrence obtained by multiplying by the marker t is triangular in j.
private theorem markerSlice_returnGF_succ {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    markerSlice (r + 1) (returnGF k) =
      PowerSeries.X ^ (r + 1) * dyckGF (k + 1) ^ (r * (k + 1) + k) := by
  induction r with
  | zero =>
    rw [returnGF_step hk, markerSlice_t_succ, markerSlice_add, markerSlice_map_mul,
      markerSlice_map_zero]
    have h0 : markerSlice 0 (returnGF k) = 0 := by rw [returnGF_step hk, markerSlice_t_zero]
    simp [h0]
  | succ r ih =>
    rw [returnGF_step hk, markerSlice_t_succ, markerSlice_add, markerSlice_map_mul,
      markerSlice_map_succ, zero_add, ih]
    rw [show (r + 1) * (k + 1) + k = (k + 1) + (r * (k + 1) + k) by ring, pow_add]
    rw [show r + 1 + 1 = 1 + (r + 1) by omega, pow_add, pow_one]
    ring

private theorem coeff_markerSlice_returnGF (k n j : ℕ) (hn : n ≠ 0) :
    coeff n (markerSlice j (returnGF k)) =
      (((kBoxPaths k n).filter fun w => skewReturns w = j).card : ℚ) := by
  rw [markerSlice, coeff_mk, coeff_returnGF, ite_eq_right hn, Polynomial.finsetSum_coeff]
  calc
    _ = ∑ w ∈ kBoxPaths k n, if skewReturns w = j then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      simp [Polynomial.coeff_X_pow, eq_comm]
    _ = _ := by simp

end kBoxPaths_returns_mean_variance

open kBoxPaths_returns_mean_variance PowerSeries

/-- Let `0 < d` and suppose that the natural number `c` satisfies `c = m / d * C(d, N)` in `ℚ`.
Then `d * c = m * C(d, N)`, and if moreover `0 < N`, then `N * c = m * C(d - 1, N - 1)`. -/
private theorem mul_eq_of_cast_eq_div_mul_choose {d m N c : ℕ} (hd : 0 < d)
    (hRat : (c : ℚ) = (m : ℚ) / (d : ℚ) * (d.choose N : ℚ)) :
    d * c = m * d.choose N ∧ (0 < N → N * c = m * (d - 1).choose (N - 1)) := by
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff (by positivity)] at hRat
    rw [mul_comm d]
    exact_mod_cast hRat
  · intro hN
    exact_mod_cast (eq_div_mul_choose_iff hd hN).mp hRat

/-- **Number of $k$-box paths of size $n$.** Let $k \ge 1$ and $n \ge 1$, and let $f_{k,n}$ be
the number of $k$-box paths of size $n$. Then
$$
((k+2)n - 1) \, f_{k,n} = \binom{(k+2)n - 1}{n},
$$
and if moreover $n \ge 2$, then
$$
(n - 1) \, f_{k,n} = (k+1) \binom{(k+2)n - 2}{n - 2}.
$$

The source also identifies $f_{k,n}$ with the number of $(k+1)$-tuples of $(k+2)$-ary trees
with $n - 1$ nodes; that identification is not part of this statement.

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Theorem 5
(`jis-2024-24.2.4-thm-5`). -/
public theorem card_kBoxPaths {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((k + 2) * n - 1) * (kBoxPaths k n).card = ((k + 2) * n - 1).choose n ∧
      (2 ≤ n → (n - 1) * (kBoxPaths k n).card = (k + 1) * ((k + 2) * n - 2).choose (n - 2)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let d := (k + 2) * (N + 1) - 1
  have hsplit : (k + 2) * (N + 1) = (k + 1) * (N + 1) + (N + 1) := by ring
  have hd : d = (k + 1) * (N + 1) + N := by dsimp [d]; omega
  have hprod : 0 < (k + 1) * (N + 1) := by positivity
  have hdpos : 0 < d := by omega
  have hRat := card_kBoxPaths_rat_succ (N := N) hk
  change ((kBoxPaths k (N + 1)).card : ℚ) =
      ((k + 1 : ℕ) : ℚ) / (d : ℚ) * (d.choose N : ℚ) at hRat
  obtain ⟨hcount, hcount'⟩ := mul_eq_of_cast_eq_div_mul_choose hdpos hRat
  constructor
  · change d * (kBoxPaths k (N + 1)).card = d.choose (N + 1)
    apply mul_right_cancel₀ (Nat.succ_ne_zero N)
    calc
      _ = ((k + 1) * d.choose N) * (N + 1) := congrArg (· * (N + 1)) hcount
      _ = d.choose N * (d - N) := by rw [hd, Nat.add_sub_cancel]; ring
      _ = _ := (Nat.choose_succ_right_eq d N).symm
  · intro hN
    change (N + 1 - 1) * (kBoxPaths k (N + 1)).card =
      (k + 1) * ((k + 2) * (N + 1) - 2).choose (N + 1 - 2)
    have hsub : (k + 2) * (N + 1) - 2 = d - 1 := by dsimp [d]; omega
    rw [Nat.add_sub_cancel, hsub, show N + 1 - 2 = N - 1 by omega]
    exact hcount' (by omega)

/-- **Mean and variance of the number of returns of $k$-box paths.** Let $k \ge 1$ and $n \ge 1$,
and let $R(\mu)$ be the number of returns (steps ending on the $x$-axis) of a path $\mu$. The
average of $R$ over the $k$-box paths of size $n$ is
$$\frac{(k+2)((k+2)n-1)}{(k+1)((k+1)n+1)},$$
and the average of $R^2$ over these paths minus the square of the average of $R$ is
$$\frac{(k+2)((k+2)n-1)((2k+1)(k+1)n-2)(n-1)}{(k+1)^2((k+1)n+1)^2((k+1)n+2)}.$$

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Corollary 11
(`jis-2024-24.2.4-cor-11`). -/
public theorem kBoxPaths_returns_mean_variance {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ w ∈ kBoxPaths k n, (skewReturns w : ℚ)) / (kBoxPaths k n).card =
        ((k + 2) * ((k + 2) * n - 1) : ℚ) / ((k + 1) * ((k + 1) * n + 1)) ∧
      (∑ w ∈ kBoxPaths k n, (skewReturns w : ℚ) ^ 2) / (kBoxPaths k n).card -
          ((∑ w ∈ kBoxPaths k n, (skewReturns w : ℚ)) / (kBoxPaths k n).card) ^ 2 =
        ((k + 2) * ((k + 2) * n - 1) * ((2 * k + 1) * (k + 1) * n - 2) * (n - 1) : ℚ) /
          ((k + 1) ^ 2 * ((k + 1) * n + 1) ^ 2 * ((k + 1) * n + 2)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let a := (k + 2) * (N + 1)
  let b := (k + 1) * (N + 1)
  have hab : a = b + (N + 1) := Nat.succ_mul _ _
  have ha : 1 ≤ a := by omega
  -- Turn both recurrences for adjacent binomial coefficients into rational ratios.
  have ratio {p q m d : ℕ} (hd : 0 < d) (h : q * m = p * d) :
      (p : ℚ) = (m : ℚ) / d * q := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm (m : ℚ)]
    exact_mod_cast h.symm
  have hS : (∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ)) =
      ((k + 2 : ℕ) : ℚ) / a * a.choose N := by
    rw [← coeff_eval_derivT_returnGF, eval_derivT_returnGF hk, coeff_succ_X_mul,
      coeff_dyckGF_pow hk (by omega), ← Nat.mul_succ]
  have hMean : (∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ)) / (kBoxPaths k (N + 1)).card =
      ((k + 2) * (a - 1) : ℚ) / ((k + 1) * (b + 1)) := by
    have hR : (a.choose N : ℚ) = (a : ℚ) / (b + 1 : ℕ) * (a - 1).choose N := by
      apply ratio (by positivity)
      simpa only [Nat.sub_add_cancel ha, show a - N = b + 1 by omega] using
        Nat.choose_mul_succ_eq (a - 1) N
    have hC : 0 < ((a - 1).choose N : ℚ) := by
      exact_mod_cast Nat.choose_pos (show N ≤ a - 1 by omega)
    rw [hS, hR, ← mul_assoc, div_mul_div_cancel₀ (show (a : ℚ) ≠ 0 by positivity),
      card_kBoxPaths_rat_succ hk, mul_div_mul_right _ _ hC.ne', Nat.cast_sub ha,
      div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    push_cast
    rw [mul_comm ((b : ℚ) + 1)]
  refine ⟨by simpa [a, b] using hMean, ?_⟩
  -- The second factorial moment is a multiple of the first, also when N = 0.
  have hQf : (∑ w ∈ kBoxPaths k (N + 1),
        (skewReturns w : ℚ) * ((skewReturns w : ℚ) - 1)) =
      4 * (N : ℚ) / (b + 2 : ℕ) * ∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ) := by
    rw [← coeff_eval_derivT_derivT_returnGF, eval_derivT_derivT_returnGF hk, mul_assoc,
      coeff_ofNat_mul, coeff_X_pow_mul']
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hR : (a.choose (N - 1) : ℚ) = (N : ℚ) / (b + 2 : ℕ) * a.choose N := by
      apply ratio (by positivity)
      simpa only [Nat.sub_add_cancel hN, show a - (N - 1) = b + 2 by omega] using
        Nat.choose_succ_right_eq a (N - 1)
    have he : (k + 2) * (N - 1) + (2 * k + 4) = a := by
      unfold a
      rw [show N + 1 = N - 1 + 2 by omega, Nat.mul_add]
      ring
    rw [ite_eq_left (by omega), show N + 1 - 2 = N - 1 by omega, coeff_dyckGF_pow hk (by omega),
      he, hR, hS]
    push_cast
    ring
  have hQ2 : (∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ) ^ 2) =
      (∑ w ∈ kBoxPaths k (N + 1),
        (skewReturns w : ℚ) * ((skewReturns w : ℚ) - 1)) +
        ∑ w ∈ kBoxPaths k (N + 1), (skewReturns w : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hQ2, hQf, add_div, mul_div_assoc, hMean]
  dsimp only [a, b]
  push_cast
  field_simp
  ring

/-- **Number of $k$-box paths with $j$ returns.** Let $k \ge 1$ and $1 \le j \le n$, and let
$r_{k,n,j}$ be the number of $k$-box paths of size $n$ with exactly $j$ returns. Then
$$
((k+2)n - j - 1) \, r_{k,n,j} = (j(k+1) - 1) \binom{(k+2)n - j - 1}{n - j},
$$
and if moreover $j < n$, then
$$
(n - j) \, r_{k,n,j} = (j(k+1) - 1) \binom{(k+2)n - j - 2}{n - j - 1}.
$$

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Theorem 9
(`jis-2024-24.2.4-thm-9`). -/
public theorem card_kBoxPaths_returns {k n j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hjn : j ≤ n) :
    ((k + 2) * n - j - 1) * ((kBoxPaths k n).filter fun w => skewReturns w = j).card =
        (j * (k + 1) - 1) * ((k + 2) * n - j - 1).choose (n - j) ∧
      (j < n → (n - j) * ((kBoxPaths k n).filter fun w => skewReturns w = j).card =
        (j * (k + 1) - 1) * ((k + 2) * n - j - 2).choose (n - j - 1)) := by
  let N := n - j
  let m := j * (k + 1) - 1
  let d := (k + 2) * n - j - 1
  let c := ((kBoxPaths k n).filter fun w => skewReturns w = j).card
  have hm0 : 0 < m := by
    have h := Nat.mul_le_mul_right (k + 1) hj
    dsimp [m]
    omega
  have hn0 : n ≠ 0 := by omega
  have hj' : j - 1 + 1 = j := by omega
  have hm : (j - 1) * (k + 1) + k = m := by
    have h : j * (k + 1) = (j - 1) * (k + 1) + (k + 1) := calc
      _ = (j - 1 + 1) * (k + 1) := congrArg (· * (k + 1)) hj'.symm
      _ = _ := by rw [Nat.add_mul, one_mul]
    dsimp [m]
    omega
  have hsplit : (k + 2) * n = (k + 2) * N + (j * (k + 1) + j) := by
    rw [show j * (k + 1) + j = (k + 2) * j by ring, ← Nat.mul_add]
    rw [show N + j = n by dsimp [N]; omega]
  have hd : (k + 2) * N + m = d := by
    have h := Nat.mul_le_mul_right (k + 1) hj
    dsimp [m, d]
    omega
  have hdpos : 0 < d := by rw [← hd]; positivity
  have hcoeff := markerSlice_returnGF_succ hk (j - 1)
  rw [hj', hm] at hcoeff
  have hRat : (c : ℚ) = (m : ℚ) / (d : ℚ) * (d.choose N : ℚ) := by
    rw [← coeff_markerSlice_returnGF k n j hn0, hcoeff, coeff_X_pow_mul', ite_eq_left hjn,
      coeff_dyckGF_pow hk hm0, hd]
  obtain ⟨hcount, hcount'⟩ := mul_eq_of_cast_eq_div_mul_choose hdpos hRat
  refine ⟨hcount, ?_⟩
  intro hjn'
  have hN : 0 < N := by dsimp [N]; omega
  change N * c = m * ((k + 2) * n - j - 2).choose (N - 1)
  have hsub : (k + 2) * n - j - 2 = d - 1 := by dsimp [d]; omega
  rw [hsub]
  exact hcount' hN

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric
public import MathlibExt.Analysis.SpecialFunctions.Gamma.AscPochhammer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kummer's confluent hypergeometric function

For real `a`, `b` and `z`, `confluentHypergeometric a b z` is Kummer's function

  `₁F₁(a; b; z) = M(a, b, z) = ∑_{n ≥ 0} (a)_n / ((b)_n n!) z ^ n`,

where `(x)_n = x (x + 1) ⋯ (x + n - 1)` is the rising factorial (Pochhammer symbol). Its
coefficients are the generalized hypergeometric coefficients
`generalizedHypergeometricCoefficient {a} {b} n` of `MathlibExt`, and on real arguments it is
the complex `generalizedHypergeometricValue {a} {b} z` (`ofReal_confluentHypergeometric`).

For `0 < a` and `0 < c`, `M(a, a + c, z)` is given by Euler's integral

  `∫₀¹ e^{z x} x ^ (a - 1) (1 - x) ^ (c - 1) dx = Γ(a) Γ(c) / Γ(a + c) · M(a, a + c, z)`,

obtained by expanding `e^{z x}` and integrating term by term against the beta integral. The
substitution `x ↦ 1 - x` then gives Kummer's transformation `M(a, a + c, z) =
e^z M(c, a + c, -z)`, again for `0 < a` and `0 < c`.

## Main definitions

* `confluentHypergeometric`: Kummer's function `₁F₁(a; b; z)` for real parameters.

## Main results

* `confluentHypergeometric_zero`: `M(a, b, 0) = 1`.
* `ofReal_confluentHypergeometric`: the real function is the generalized hypergeometric value
  `generalizedHypergeometricValue {a} {b} z` at real arguments.
* `hasSum_confluentHypergeometric`: for `0 < a`, `0 < c` the series converges to
  `M(a, a + c, z)`.
* `integral_exp_mul_rpow_mul_one_sub_rpow`: Euler's integral representation.
* `confluentHypergeometric_pos`: `M(a, a + c, z) > 0` for `0 < a`, `0 < c`.
* `confluentHypergeometric_eq_exp_mul_neg`: Kummer's transformation.

## References

* NIST Digital Library of Mathematical Functions, §13.2 (13.2.2, the series; 13.2.39, Kummer's
  transformation) and §13.4 (13.4.1, the integral representation).
* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, 13.1.2, 13.1.27 and
  13.2.1.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped Nat

namespace MetaMathlibExt.GeneralizedHypergeometric

/-- **Kummer's confluent hypergeometric function.** For real numbers $a$, $b$ and $z$,
$${}_1F_1(a; b; z) = M(a, b, z) = \sum_{n \ge 0} \frac{(a)_n}{(b)_n \, n!} z^n,$$
where $(x)_n = x(x+1)\cdots(x+n-1)$, with $(x)_0 = 1$, is the rising factorial; the $n$-th
coefficient is the generalized hypergeometric coefficient with upper parameter $a$ and lower
parameter $b$. Division by zero gives $0$, so a term whose $(b)_n$ vanishes is $0$, and the
sum of a series that is not summable is $0$. -/
noncomputable def confluentHypergeometric (a b z : ℝ) : ℝ :=
  ∑' n : ℕ, generalizedHypergeometricCoefficient ({a} : Multiset ℝ) {b} n * z ^ n

/-- **Kummer's function at the origin.** For all real $a$ and $b$, ${}_1F_1(a; b; 0) = 1$. -/
theorem confluentHypergeometric_zero (a b : ℝ) : confluentHypergeometric a b 0 = 1 := by
  rw [confluentHypergeometric, tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
  simp

-- The coefficients of `confluentHypergeometric` in closed form.
private theorem coefficient_singleton (a b : ℝ) (n : ℕ) :
    generalizedHypergeometricCoefficient ({a} : Multiset ℝ) {b} n =
      (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * ((ascPochhammer ℝ n).eval b)⁻¹ := by
  simp [generalizedHypergeometricCoefficient]

-- Rising factorials commute with the embedding `ℝ → ℂ`.
private theorem ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  rw [← ascPochhammer_map Complex.ofRealHom n, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply Complex.ofRealHom x).symm

/-- **Kummer's function as a generalized hypergeometric value.** For all real $a$, $b$ and $z$,
the real number ${}_1F_1(a; b; z)$, viewed as a complex number, is the value at $z$ of the
generalized hypergeometric series with upper parameter $a$ and lower parameter $b$,
$\sum_{n \ge 0} \frac{(a)_n}{(b)_n \, n!} z^n$ summed in $\mathbb{C}$ (with the same conventions
for division by zero and for series that are not summable). -/
theorem ofReal_confluentHypergeometric (a b z : ℝ) :
    ((confluentHypergeometric a b z : ℝ) : ℂ) =
      generalizedHypergeometricValue ({(a : ℂ)} : Multiset ℂ) {(b : ℂ)} (z : ℂ) := by
  rw [confluentHypergeometric, Complex.ofReal_tsum, generalizedHypergeometricValue]
  congr 1
  funext n
  rw [Complex.ofReal_mul, Complex.ofReal_pow, coefficient_singleton]
  simp only [generalizedHypergeometricCoefficient, Multiset.map_singleton,
    Multiset.prod_singleton, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ofReal_ascPochhammer_eval]

-- The beta integral: `∫₀¹ x ^ (p - 1) (1 - x) ^ (q - 1) dx = Γ(p) Γ(q) / Γ(p + q)` for
-- `0 < p` and `0 < q`.
private theorem integral_rpow_mul_one_sub_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  apply Complex.ofReal_injective
  have h1 : ((∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) =
      Complex.betaIntegral p q := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
    push_cast
    rfl
  have hs : 0 < (p : ℂ).re := by simpa using hp
  have ht : 0 < (q : ℂ).re := by simpa using hq
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have hne := Complex.Gamma_ne_zero_of_re_pos (s := (p : ℂ) + (q : ℂ))
    (by rw [Complex.add_re]; linarith)
  rw [h1]
  push_cast [← Complex.Gamma_ofReal]
  rw [hG, mul_div_cancel_left₀ _ hne]

-- The beta weight `x ^ (p - 1) (1 - x) ^ (q - 1)` is integrable on `[0, 1]` for `0 < p` and
-- `0 < q`.
private theorem intervalIntegrable_rpow_mul_one_sub_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1)) volume 0 1 := by
  by_contra h
  have h0 := intervalIntegral.integral_undef h
  rw [integral_rpow_mul_one_sub_rpow hp hq] at h0
  exact (div_pos (mul_pos (Real.Gamma_pos_of_pos hp) (Real.Gamma_pos_of_pos hq))
    (Real.Gamma_pos_of_pos (add_pos hp hq))).ne' h0

-- `Γ(a + n) Γ(c) / Γ(a + n + c) = Γ(a) Γ(c) / Γ(a + c) · (a)_n / (a + c)_n` for `0 < a` and
-- `0 < c`.
private theorem Gamma_ratio_add_nat {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    Real.Gamma (a + n) * Real.Gamma c / Real.Gamma (a + n + c) =
      Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) *
        ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + c)) := by
  have hac : 0 < a + c := add_pos ha hc
  have h1 := Real.Gamma_add_nat_eq (a := a) n fun j _ => by positivity
  have h2 := Real.Gamma_add_nat_eq (a := a + c) n fun j _ => by positivity
  rw [show a + n + c = a + c + n by ring, h1, h2]
  have hG := (Real.Gamma_pos_of_pos hac).ne'
  have hP := (ascPochhammer_pos n (a + c) hac).ne'
  field_simp

-- Term-by-term integration of the exponential series against the beta weight, for `0 < a`
-- and `0 < c`.
private theorem hasSum_integral_exp_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℝ) :
    HasSum (fun n : ℕ => Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) *
        (generalizedHypergeometricCoefficient ({a} : Multiset ℝ) {a + c} n * z ^ n))
      (∫ x in (0 : ℝ)..1, Real.exp (z * x) * x ^ (a - 1) * (1 - x) ^ (c - 1)) := by
  set w : ℝ → ℝ := fun x => x ^ (a - 1) * (1 - x) ^ (c - 1) with hw
  have hwi : IntervalIntegrable w volume 0 1 := intervalIntegrable_rpow_mul_one_sub_rpow ha hc
  have hfun : (fun x : ℝ => Real.exp (z * x) * x ^ (a - 1) * (1 - x) ^ (c - 1)) =
      fun x => Real.exp (z * x) * w x := by
    funext x
    simp only [hw]
    ring
  rw [hfun]
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1)
    (F := fun (n : ℕ) (x : ℝ) => (z * x) ^ n / (n ! : ℝ) * w x)
    (f := fun x => Real.exp (z * x) * w x)
    (fun n x => |z| ^ n / (n ! : ℝ) * w x)
    (fun n => by
      refine (Measurable.aestronglyMeasurable ?_)
      simp only [hw]
      fun_prop)
    (fun n => Filter.Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      have hw0 : 0 ≤ w x := by
        simp only [hw]
        exact mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_nonneg (sub_nonneg.2 hx.2) _)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hw0, abs_pow, abs_mul,
        abs_of_pos hx.1, Nat.abs_cast]
      have hxn : (|z| * x) ^ n ≤ |z| ^ n := by
        rw [mul_pow]
        calc |z| ^ n * x ^ n ≤ |z| ^ n * 1 := by
              gcongr
              exact pow_le_one₀ hx.1.le hx.2
          _ = |z| ^ n := mul_one _
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxn (by positivity)) hw0)
    (Filter.Eventually.of_forall fun x _ =>
      ((NormedSpace.expSeries_div_summable (𝔸 := ℝ) |z|).mul_right (w x)))
    (by
      have hsum : (fun x => ∑' n : ℕ, |z| ^ n / (n ! : ℝ) * w x) =
          fun x => Real.exp |z| * w x := by
        funext x
        rw [tsum_mul_right, Real.exp_eq_exp_ℝ,
          (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |z|).tsum_eq]
      rw [hsum]
      exact hwi.const_mul _)
    (Filter.Eventually.of_forall fun x _ => by
      have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (z * x)).mul_right (w x)
      rwa [← Real.exp_eq_exp_ℝ] at h)
  refine hmain.congr_fun fun n => ?_
  -- compute the `n`-th integral
  have hint : ∫ x in (0 : ℝ)..1, (z * x) ^ n / (n ! : ℝ) * w x =
      z ^ n / (n ! : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (a + n - 1) * (1 - x) ^ (c - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp only [hw]
    rw [show a + n - 1 = (a - 1) + n by ring, Real.rpow_add_natCast hx.1.ne', mul_pow]
    ring
  rw [hint, integral_rpow_mul_one_sub_rpow (by positivity) hc, Gamma_ratio_add_nat ha hc n,
    coefficient_singleton]
  have hP := (ascPochhammer_pos n (a + c) (add_pos ha hc)).ne'
  have hF : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- **Convergence of Kummer's series.** For real $a > 0$, $c > 0$ and every real $z$, the series
$\sum_{n \ge 0} \frac{(a)_n}{(a+c)_n \, n!} z^n$ converges (unconditionally) to
${}_1F_1(a; a + c; z)$. -/
theorem hasSum_confluentHypergeometric {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℝ) :
    HasSum (fun n : ℕ => generalizedHypergeometricCoefficient ({a} : Multiset ℝ) {a + c} n * z ^ n)
      (confluentHypergeometric a (a + c) z) := by
  have hB : Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) ≠ 0 :=
    (div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hc))
      (Real.Gamma_pos_of_pos (add_pos ha hc))).ne'
  have h := (hasSum_integral_exp_mul ha hc z).div_const
    (Real.Gamma a * Real.Gamma c / Real.Gamma (a + c))
  simp only [mul_div_cancel_left₀ _ hB] at h
  rw [confluentHypergeometric, h.tsum_eq]
  exact h

/-- **Euler's integral representation of Kummer's function.** For real $a > 0$, $c > 0$ and
every real $z$,
$$\int_0^1 e^{z x} x^{a-1} (1-x)^{c-1} \, dx
  = \frac{\Gamma(a)\,\Gamma(c)}{\Gamma(a+c)} \, {}_1F_1(a; a + c; z),$$
where $x^{a-1}$ and $(1-x)^{c-1}$ are real powers and $\Gamma(a)\Gamma(c)/\Gamma(a+c)$ is the
beta function $B(a, c)$. -/
theorem integral_exp_mul_rpow_mul_one_sub_rpow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.exp (z * x) * x ^ (a - 1) * (1 - x) ^ (c - 1) =
      Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) * confluentHypergeometric a (a + c) z := by
  rw [← ((hasSum_confluentHypergeometric ha hc z).mul_left
    (Real.Gamma a * Real.Gamma c / Real.Gamma (a + c))).tsum_eq,
    (hasSum_integral_exp_mul ha hc z).tsum_eq]

/-- **Positivity of Kummer's function.** For real $a > 0$, $c > 0$ and every real $z$,
${}_1F_1(a; a + c; z) > 0$. -/
theorem confluentHypergeometric_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℝ) :
    0 < confluentHypergeometric a (a + c) z := by
  have hB : 0 < Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hc))
      (Real.Gamma_pos_of_pos (add_pos ha hc))
  have hI : 0 < ∫ x in (0 : ℝ)..1, Real.exp (z * x) * x ^ (a - 1) * (1 - x) ^ (c - 1) := by
    have hwi := intervalIntegrable_rpow_mul_one_sub_rpow ha hc
    have hi : IntervalIntegrable
        (fun x : ℝ => Real.exp (z * x) * x ^ (a - 1) * (1 - x) ^ (c - 1)) volume 0 1 := by
      have h := hwi.continuousOn_mul (g := fun x : ℝ => Real.exp (z * x)) (by fun_prop)
      refine h.congr fun x _ => ?_
      ring
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun x hx => ?_) zero_lt_one
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx.1 _))
      (Real.rpow_pos_of_pos (sub_pos.2 hx.2) _)
  rw [integral_exp_mul_rpow_mul_one_sub_rpow ha hc z] at hI
  exact pos_of_mul_pos_right hI hB.le

/-- **Kummer's transformation.** For real $a > 0$, $c > 0$ and every real $z$,
$${}_1F_1(a; a + c; z) = e^{z} \, {}_1F_1(c; a + c; -z).$$ -/
theorem confluentHypergeometric_eq_exp_mul_neg {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℝ) :
    confluentHypergeometric a (a + c) z = Real.exp z * confluentHypergeometric c (a + c) (-z) := by
  have hB : Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) ≠ 0 :=
    (div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hc))
      (Real.Gamma_pos_of_pos (add_pos ha hc))).ne'
  have h1 := integral_exp_mul_rpow_mul_one_sub_rpow ha hc z
  have h2 := integral_exp_mul_rpow_mul_one_sub_rpow hc ha (-z)
  have hsub : ∫ x in (0 : ℝ)..1, Real.exp (z * x) * x ^ (a - 1) * (1 - x) ^ (c - 1) =
      Real.exp z * ∫ x in (0 : ℝ)..1, Real.exp (-z * x) * x ^ (c - 1) * (1 - x) ^ (a - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => Real.exp z * (Real.exp (-z * x) * x ^ (c - 1) * (1 - x) ^ (a - 1)))
      (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simp only [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show (1 : ℝ) - (1 - x) = x by ring, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
      show z + -z * (1 - x) = z * x by ring]
    ring
  rw [hsub, h2, show c + a = a + c by ring] at h1
  have h3 : Real.Gamma c * Real.Gamma a / Real.Gamma (a + c) =
      Real.Gamma a * Real.Gamma c / Real.Gamma (a + c) := by ring
  rw [h3] at h1
  apply mul_left_cancel₀ hB
  rw [← h1]
  ring

end MetaMathlibExt.GeneralizedHypergeometric

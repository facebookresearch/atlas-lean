/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Series.RiemannRearrangement
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sine series for ramp forcing with zero endpoint values

Let $u$ be continuous on $[0, 1]$ and differentiable on $(0, 1)$, with $u'' + 2u = t$ on
$(0, 1)$ (where $u''$ is Mathlib's `deriv (deriv u)`) and $u(0) = u(1) = 0$. Its sine coefficients
are $2\int_0^1 u(t)\sin(n\pi t)\,dt = 2(-1)^{n+1}/(n\pi(2 - n^2\pi^2))$ (for $n \ge 1$; at
$n = 0$ both sides are $0$), and its Fourier sine series
$\sum_{n \ge 1} 2(-1)^{n+1}/(n\pi(2 - n^2\pi^2)) \sin(n\pi t)$ converges to $u(t)$ at every
$t \in [0, 1]$.

## Main statements

* `MathlibExt.Analysis.Fourier.rampForcing_sineSeries`: the sine coefficients and the convergence
  in order of the sine series.
* `MathlibExt.Analysis.Fourier.rampForcing_sineSeries_hasSum`: the same with unconditional
  convergence (`HasSum`).

## Implementation notes

Differentiability on $(0, 1)$ is `DifferentiableOn ℝ u (Set.Ioo 0 1)`, and $u''(t)$ is
`deriv (deriv u) t`. No separate differentiability hypothesis on `deriv u` is needed: it follows
from the others, so the source's twice-differentiable setting is the special case. Where
`deriv u` is not differentiable, Mathlib's `deriv` is $0$ and the equation forces $u(t) = t/2$;
a zero of $u(t) - t/2$ in $(0, 1)$ is then ruled out by the sinusoidal form of $u - t/2$ between
consecutive zeros, which are less than $\pi/\sqrt2$ apart. The series is written
with $n + 1$ in place of $n$, so that its index runs over all natural numbers. Convergence in
order is main's `MathlibExt.Analysis.Series.RiemannRearrangementWanted.OrderedHasSum` (the partial
sums $\sum_{n=0}^{N-1}$ of the shifted series, that is $\sum_{n=1}^{N}$ of the series, tend to
the sum); `HasSum`, unconditional convergence, implies it for any real series
(`HasSum.tendsto_sum_nat`). The coefficients have size $O(n^{-3})$, which is what makes the series
summable.

The proof is derived here. First, $u$ equals $g(t) = t/2 - \sin(\sqrt2 t)/(2\sin\sqrt2)$ on
$[0, 1]$: the difference solves $w'' = -2w$ on $(0, 1)$, its Wronskians with $\sin(\sqrt2 t)$ and
$\cos(\sqrt2 t)$ are constant there, so it is a combination of the two, and the boundary values
force it to vanish ($\sin\sqrt2 \ne 0$ since $0 < \sqrt2 < \pi$). The coefficients of $g$ are then
integrals with explicit antiderivatives. For the convergence, $g$ is odd and vanishes at $\pm1$, so
its $2$-periodic extension is a continuous function on `AddCircle (2 : ℝ)` (built with
`AddCircle.liftIco`); its complex Fourier coefficients are summable, so Mathlib's
`has_pointwise_sum_fourier_series_of_summable` gives the pointwise sum, and pairing the
frequencies $\pm n$ gives the sine series.

Main's `FourierSineODE.contDiff_and_solves_sine_series` is a different statement: it builds a
solution of $y'' + 2y = g$ from a sine series $g$ with coefficients $O(n^{-\alpha})$,
$\alpha > 1$, on the whole line.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.4.3, Example 4.4.3,
  pp. 222–223)][lebl2026diffyqs] (not read; unverified)
-/

public section

open Real Set

namespace MathlibExt.Analysis.Fourier

private theorem hasDerivAt_Ψs (a b s : ℝ) (hab : b ^ 2 - a ^ 2 ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun x => (Real.sin (b * x) / b ^ 2 - x * Real.cos (b * x) / b) / 2 -
        (a * Real.cos (a * x) * Real.sin (b * x) - b * Real.sin (a * x) * Real.cos (b * x)) /
          ((b ^ 2 - a ^ 2) * (2 * s)))
      ((x / 2 - Real.sin (a * x) / (2 * s)) * Real.sin (b * x)) x := by
  have hsin : ∀ c : ℝ, HasDerivAt (fun x => Real.sin (c * x)) (c * Real.cos (c * x)) x :=
    fun c => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).sin
  have hcos : ∀ c : ℝ, HasDerivAt (fun x => Real.cos (c * x)) (-(c * Real.sin (c * x))) x :=
    fun c => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).cos
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using hasDerivAt_const x (0 : ℝ)
  have h1 := (((hsin b).div_const (b ^ 2)).sub
    (((hasDerivAt_id x).mul (hcos b)).div_const b)).div_const 2
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [mul_zero, div_zero, sub_zero]
    convert h1 using 1
    · funext y; simp [id]
    · simp only [id]
      field_simp
      ring
  have h2 := ((((hcos a).const_mul a).mul (hsin b)).sub
    (((hsin a).const_mul b).mul (hcos b))).div_const
    ((b ^ 2 - a ^ 2) * (2 * s))
  have := h1.sub h2
  convert this using 1
  · funext y; simp [id]
  · simp only [id]
    field_simp
    ring

private theorem hasDerivAt_Ψc (a b s : ℝ) (hb : b ≠ 0) (hab : b ^ 2 - a ^ 2 ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun x => (Real.cos (b * x) / b ^ 2 + x * Real.sin (b * x) / b) / 2 -
        (-(a * Real.cos (a * x) * Real.cos (b * x)) - b * Real.sin (a * x) * Real.sin (b * x)) /
          ((a ^ 2 - b ^ 2) * (2 * s)))
      ((x / 2 - Real.sin (a * x) / (2 * s)) * Real.cos (b * x)) x := by
  have hsin : ∀ c : ℝ, HasDerivAt (fun x => Real.sin (c * x)) (c * Real.cos (c * x)) x :=
    fun c => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).sin
  have hcos : ∀ c : ℝ, HasDerivAt (fun x => Real.cos (c * x)) (-(c * Real.sin (c * x))) x :=
    fun c => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).cos
  have hab' : a ^ 2 - b ^ 2 ≠ 0 := fun h => hab (by linarith)
  have h1 := (((hcos b).div_const (b ^ 2)).add
    (((hasDerivAt_id x).mul (hsin b)).div_const b)).div_const 2
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [mul_zero, div_zero, sub_zero]
    convert h1 using 1
    · funext y; simp [id]
    · simp only [id]
      field_simp
      ring
  have h2 := ((((hcos a).const_mul a).mul (hcos b)).neg.sub
    (((hsin a).const_mul b).mul (hsin b))).div_const
    ((a ^ 2 - b ^ 2) * (2 * s))
  have := h1.sub h2
  convert this using 1
  · funext y; simp [id]
  · simp only [id]
    field_simp
    ring

private theorem hasDerivAt_Ψ0 (a s : ℝ) (x : ℝ) :
    HasDerivAt (fun x => x ^ 2 / 4 + Real.cos (a * x) / (2 * s * a))
      (x / 2 - Real.sin (a * x) / (2 * s)) x := by
  have hcos : ∀ c : ℝ, HasDerivAt (fun x => Real.cos (c * x)) (-(c * Real.sin (c * x))) x :=
    fun c => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).cos
  by_cases h : a = 0 ∨ s = 0
  · have hc0 : ∀ y : ℝ, Real.cos (a * y) / (2 * s * a) = 0 := by
      intro y; rcases h with rfl | rfl <;> simp
    have hs0 : Real.sin (a * x) / (2 * s) = 0 := by rcases h with rfl | rfl <;> simp
    simp only [hc0, hs0, add_zero, sub_zero]
    convert (hasDerivAt_pow 2 x).div_const 4 using 1
    ring
  push Not at h
  obtain ⟨ha, hs⟩ := h
  have := ((hasDerivAt_pow 2 x).div_const 4).add ((hcos a).div_const (2 * s * a))
  convert this using 1
  field_simp
  ring

private theorem sqrt_two_lt_pi : √2 < π := by
  linarith [Real.sqrt_two_lt_three_halves, Real.pi_gt_three]

/-- `n² π² ≠ 2` for a nonzero integer `n`. -/
private theorem sq_mul_pi_sq_ne_two {n : ℤ} : (n * π) ^ 2 - √2 ^ 2 ≠ 0 := by
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by
      rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
    exact_mod_cast this
  have h3 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- The value `S n` of `∫_{-1}^1 g(x) sin(nπx) dx`. -/
private theorem integral_g_mul_sin (n : ℤ) :
    ∫ x in (-1 : ℝ)..1, (x / 2 - Real.sin (√2 * x) / (2 * Real.sin √2)) * Real.sin (n * π * x) =
      -2 * Real.cos (n * π) / (n * π * (2 - n ^ 2 * π ^ 2)) := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi (by positivity) sqrt_two_lt_pi).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hb : (n : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero
  have hab := sq_mul_pi_sq_ne_two (n := n)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Ψs √2 (n * π) _ hab x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hsin : Real.sin (n * π) = 0 := Real.sin_int_mul_pi n
  simp only [mul_one, mul_neg, Real.sin_neg, Real.cos_neg, hsin, neg_zero, zero_div, mul_zero,
    zero_sub,
    neg_mul, one_mul]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2] at hab ⊢
  rw [show (n : ℝ) ^ 2 * π ^ 2 = ((n : ℝ) * π) ^ 2 by ring]
  generalize (n : ℝ) * π = B at *
  generalize Real.cos B = σ
  have hd : 2 - B ^ 2 ≠ 0 := fun h => hab (by linear_combination -h)
  field_simp
  ring

/-- `∫_{-1}^1 g(x) cos(nπx) dx = 0`. -/
private theorem integral_g_mul_cos (n : ℤ) :
    ∫ x in (-1 : ℝ)..1, (x / 2 - Real.sin (√2 * x) / (2 * Real.sin √2)) * Real.cos (n * π * x) =
      0 := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi (by positivity) sqrt_two_lt_pi).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_Ψ0 √2 _ x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [Real.cos_neg]
  have hb : (n : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero
  have hab := sq_mul_pi_sq_ne_two (n := n)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Ψc √2 (n * π) _ hb hab x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_one, mul_neg, Real.sin_neg, Real.cos_neg]
  ring

/-- The half-interval value used for the sine coefficients. -/
private theorem integral_g_mul_sin_half (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (x / 2 - Real.sin (√2 * x) / (2 * Real.sin √2)) * Real.sin (n * π * x) =
      -Real.cos (n * π) / (n * π * (2 - n ^ 2 * π ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs := (Real.sin_pos_of_pos_of_lt_pi (by positivity) sqrt_two_lt_pi).ne'
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hb : (n : ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) Real.pi_ne_zero
  have hab := sq_mul_pi_sq_ne_two (n := (n : ℤ))
  push_cast at hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Ψs √2 (n * π) _ hab x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hsin : Real.sin (n * π) = 0 := Real.sin_nat_mul_pi n
  simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero, hsin, zero_div, sub_zero, zero_sub]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2] at hab ⊢
  rw [show (n : ℝ) ^ 2 * π ^ 2 = ((n : ℝ) * π) ^ 2 by ring]
  generalize (n : ℝ) * π = B at *
  generalize Real.cos B = σ
  have hd : 2 - B ^ 2 ≠ 0 := fun h => hab (by linear_combination -h)
  field_simp
  ring

/-- The explicit solution $t/2 - \sin(\sqrt2 t)/(2\sin\sqrt2)$. -/
private noncomputable def g (x : ℝ) : ℝ := x / 2 - Real.sin (√2 * x) / (2 * Real.sin √2)

/-- The sine coefficient $-2\cos(n\pi)/(n\pi(2 - n^2\pi^2))$, zero at $n = 0$. -/
private noncomputable def S (n : ℤ) : ℝ := -2 * Real.cos (n * π) / (n * π * (2 - n ^ 2 * π ^ 2))

private theorem g_one : g 1 = 0 := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi (by positivity) sqrt_two_lt_pi).ne'
  simp only [g, mul_one]
  field_simp
  ring

private theorem g_neg_one : g (-1) = 0 := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi (by positivity) sqrt_two_lt_pi).ne'
  simp only [g, mul_neg, mul_one, Real.sin_neg]
  field_simp
  ring

private theorem fact_two_pos : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩

attribute [local instance] fact_two_pos

/-- The $2$-periodic extension of the explicit solution, as a continuous function on the circle. -/
private noncomputable def F : C(AddCircle (2 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco 2 (-1) (fun x => (g x : ℂ)),
    AddCircle.liftIco_continuous (by norm_num [g_one, g_neg_one]) (by unfold g; fun_prop)⟩

private theorem fourierCoeff_F (n : ℤ) : fourierCoeff F n = ((-(S n) / 2 : ℝ) : ℂ) * Complex.I := by
  have key : ∀ x : ℝ, fourier (-n) (x : AddCircle ((-1 : ℝ) + 2 - -1)) • (g x : ℂ) =
      ((Real.cos (n * π * x) * g x : ℝ) : ℂ) -
        ((Real.sin (n * π * x) * g x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [fourier_coe_apply, smul_eq_mul]
    have : 2 * π * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (((-1 : ℝ) + 2 - -1 : ℝ) : ℂ) =
        ((-(n * π * x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  change fourierCoeff (AddCircle.liftIco 2 (-1) (fun x => (g x : ℂ))) n = _
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral,
    intervalIntegral.integral_congr (fun x _ => key x)]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; unfold g; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold g; fun_prop),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h1 : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [h1]
  have hc : ∫ x in (-1 : ℝ)..1, Real.cos (n * π * x) * g x = 0 := by
    rw [← integral_g_mul_cos n]
    congr 1
    funext x
    simp only [g]
    ring
  have hs : ∫ x in (-1 : ℝ)..1, Real.sin (n * π * x) * g x = S n := by
    rw [S, ← integral_g_mul_sin n]
    congr 1
    funext x
    simp only [g]
    ring
  rw [hc, hs]
  push_cast
  norm_num
  ring

private theorem S_neg (n : ℤ) : S (-n) = -S n := by
  simp only [S, Int.cast_neg, neg_mul, Real.cos_neg, neg_sq]
  rw [div_neg]

private theorem S_zero : S 0 = 0 := by simp [S]

private theorem norm_fourierCoeff_F_le (n : ℤ) : ‖fourierCoeff F n‖ ≤ |(n : ℝ)| ^ (-(3 : ℝ)) := by
  rw [fourierCoeff_F, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [S_zero]
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := by
    have := Int.one_le_abs hn
    exact_mod_cast this
  have hpi := Real.pi_gt_three
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith
  have hpi2 : (9 : ℝ) < π ^ 2 := by nlinarith
  have hbig : (9 : ℝ) < (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hn2 (sq_nonneg π)]
  have hD : |(n : ℝ) * π * (2 - n ^ 2 * π ^ 2)| = |(n : ℝ)| * π * ((n : ℝ) ^ 2 * π ^ 2 - 2) := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_neg (show (2 : ℝ) - n ^ 2 * π ^ 2 < 0 by linarith), neg_sub]
  rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
  set N := |(n : ℝ)| with hNdef
  have hn2N : (n : ℝ) ^ 2 = N ^ 2 := (sq_abs _).symm
  rw [hn2N] at hbig
  have hNpos : 0 < N := by linarith
  have hDge : 2 * N ^ 3 ≤ N * π * (N ^ 2 * π ^ 2 - 2) := by
    have h1 : 2 * N ^ 2 ≤ N ^ 2 * π ^ 2 - 2 := by nlinarith
    have h2 : N * 1 ≤ N * π := by nlinarith
    nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]
  have hSle : |S n| ≤ 2 / (N * π * (N ^ 2 * π ^ 2 - 2)) := by
    simp only [S]
    rw [abs_div, abs_mul, abs_neg, abs_two, hD, hn2N]
    have hc : 2 * |Real.cos (n * π)| ≤ 2 := by
      have := Real.abs_cos_le_one (n * π)
      linarith
    have h3 : 0 < N ^ 2 * π ^ 2 - 2 := by linarith
    exact div_le_div_of_nonneg_right hc (by positivity)
  calc |-S n / 2| = |S n| / 2 := by rw [abs_div, abs_neg, abs_two]
    _ ≤ (2 / (N * π * (N ^ 2 * π ^ 2 - 2))) / 2 := by gcongr
    _ = 1 / (N * π * (N ^ 2 * π ^ 2 - 2)) := by ring
    _ ≤ 1 / (2 * N ^ 3) := by
      have h3 : 0 < N ^ 2 * π ^ 2 - 2 := by linarith
      gcongr
    _ ≤ (N ^ 3)⁻¹ := by
      rw [one_div]
      gcongr
      nlinarith [pow_pos hNpos 3]

private theorem summable_fourierCoeff_F : Summable (fourierCoeff F) :=
  Summable.of_norm_bounded (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3))
    norm_fourierCoeff_F_le

private theorem F_coe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (t : AddCircle (2 : ℝ)) = g t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    have : ((1 : ℝ) : AddCircle (2 : ℝ)) = ((-1 : ℝ) : AddCircle (2 : ℝ)) := by
      have := AddCircle.coe_add_period (2 : ℝ) (-1)
      norm_num at this
      exact this
    rw [this]
    change AddCircle.liftIco 2 (-1) (fun x => (g x : ℂ)) _ = _
    rw [AddCircle.liftIco_coe_apply (by norm_num)]
    simp [g_one, g_neg_one]
  · change AddCircle.liftIco 2 (-1) (fun x => (g x : ℂ)) _ = _
    rw [AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by linarith⟩]

private theorem hasSum_g (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => S n * Real.sin (n * π * t)) (g t) := by
  have hsum := has_pointwise_sum_fourier_series_of_summable summable_fourierCoeff_F
    (t : AddCircle (2 : ℝ))
  rw [F_coe t ht] at hsum
  have hpair := hsum.nat_add_neg
  have hterm : ∀ n : ℕ, fourierCoeff F n • fourier n (t : AddCircle (2 : ℝ)) +
      fourierCoeff F (-n) • fourier (-n) (t : AddCircle (2 : ℝ)) =
        ((S n * Real.sin (n * π * t) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeff_F, fourierCoeff_F, S_neg, fourier_coe_apply, fourier_coe_apply, smul_eq_mul,
      smul_eq_mul]
    have e1 : 2 * π * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ) / ((2 : ℝ) : ℂ) =
        ((n * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : 2 * π * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) / ((2 : ℝ) : ℂ) =
        ((-(n * π * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hterm] at hpair
  have h0 : fourierCoeff F 0 • fourier 0 (t : AddCircle (2 : ℝ)) = 0 := by
    rw [fourierCoeff_F, S_zero]
    simp
  rw [h0, add_zero] at hpair
  exact_mod_cast hpair

private theorem eq_explicit_of_rampForcing {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hd : DifferentiableOn ℝ u (Ioo 0 1)) (hd2 : DifferentiableOn ℝ (deriv u) (Ioo 0 1))
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) (h0 : u 0 = 0) (h1 : u 1 = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = t / 2 - Real.sin (√2 * t) / (2 * Real.sin √2) := by
  set a := √2 with ha
  have ha2 : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hapos : 0 < a := by positivity
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi hapos sqrt_two_lt_pi
  set g : ℝ → ℝ := fun t => t / 2 - Real.sin (a * t) / (2 * Real.sin a) with hg
  set w : ℝ → ℝ := fun t => u t - g t with hw
  -- derivatives of g
  have hg1 : ∀ t, HasDerivAt g (1 / 2 - a * Real.cos (a * t) / (2 * Real.sin a)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (a * t)) (Real.cos (a * t) * a) t := by
      have := ((hasDerivAt_id t).const_mul a).sin
      simpa [mul_comm] using this
    have := h1.sub (h2.div_const (2 * Real.sin a))
    convert this using 1
    ring
  have hg2 : ∀ t, HasDerivAt (fun t => 1 / 2 - a * Real.cos (a * t) / (2 * Real.sin a))
      (a ^ 2 * Real.sin (a * t) / (2 * Real.sin a)) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (a * t)) (-Real.sin (a * t) * a) t := by
      have := ((hasDerivAt_id t).const_mul a).cos
      simpa [mul_comm] using this
    have := ((h2.const_mul a).div_const (2 * Real.sin a)).const_sub (1 / 2)
    convert this using 1
    ring
  have hderiv_g : deriv g = fun t => 1 / 2 - a * Real.cos (a * t) / (2 * Real.sin a) := by
    funext t; exact (hg1 t).deriv
  -- w on (0,1)
  have hw1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (deriv u t - deriv g t) t := by
    intro t ht
    have hu : HasDerivAt u (deriv u t) t :=
      (hd.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
    exact hu.sub (hg1 t |>.differentiableAt.hasDerivAt)
  have hw2 : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => deriv u s - deriv g s) (-2 * w t) t := by
    intro t ht
    have hu : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      (hd2.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
    have hg' : HasDerivAt (deriv g) (a ^ 2 * Real.sin (a * t) / (2 * Real.sin a)) t := by
      rw [hderiv_g]; exact hg2 t
    have := hu.sub hg'
    convert this using 1
    have hdd : deriv (deriv u) t = t - 2 * u t := by linarith [hode t ht]
    rw [hdd]
    simp only [hw, hg]
    rw [ha2]
    field_simp
    ring
  -- the two Wronskians are constant on (0,1)
  set W1 : ℝ → ℝ := fun t =>
    w t * (a * Real.cos (a * t)) - (deriv u t - deriv g t) * Real.sin (a * t)
  set W2 : ℝ → ℝ := fun t =>
    w t * (-(a * Real.sin (a * t))) - (deriv u t - deriv g t) * Real.cos (a * t)
  have hs1 : ∀ t, HasDerivAt (fun t : ℝ => Real.sin (a * t)) (a * Real.cos (a * t)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul a).sin
    simpa [mul_comm] using this
  have hc1 : ∀ t, HasDerivAt (fun t : ℝ => Real.cos (a * t)) (-(a * Real.sin (a * t))) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul a).cos
    simpa [mul_comm] using this
  have hW1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W1 0 t := by
    intro t ht
    have h := ((hw1 t ht).mul ((hc1 t).const_mul a)).sub ((hw2 t ht).mul (hs1 t))
    have e : (deriv u t - deriv g t) * (a * Real.cos (a * t)) +
        w t * (a * -(a * Real.sin (a * t))) -
        (-2 * w t * Real.sin (a * t) + (deriv u t - deriv g t) * (a * Real.cos (a * t))) = 0 := by
      linear_combination (-(w t * Real.sin (a * t))) * ha2
    rw [e] at h
    exact h
  have hW2 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W2 0 t := by
    intro t ht
    have hns : HasDerivAt (fun t => -(a * Real.sin (a * t))) (-(a * (a * Real.cos (a * t)))) t :=
      ((hs1 t).const_mul a).fun_neg
    have h := ((hw1 t ht).mul hns).sub ((hw2 t ht).mul (hc1 t))
    have e : (deriv u t - deriv g t) * -(a * Real.sin (a * t)) +
        w t * -(a * (a * Real.cos (a * t))) -
        (-2 * w t * Real.cos (a * t) + (deriv u t - deriv g t) * -(a * Real.sin (a * t))) = 0 := by
      linear_combination (-(w t * Real.cos (a * t))) * ha2
    rw [e] at h
    exact h
  have hconst : ∀ (W : ℝ → ℝ), (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 t) →
      ∀ t ∈ Ioo (0 : ℝ) 1, W t = W (1 / 2) := by
    intro W hW t ht
    have hdiff : DifferentiableOn ℝ W (Ioo 0 1) := fun x hx =>
      (hW x hx).differentiableAt.differentiableWithinAt
    have hzero : EqOn (deriv W) 0 (Ioo 0 1) := fun x hx => (hW x hx).deriv
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero ht
      ⟨by norm_num, by norm_num⟩
  set α := W1 (1 / 2)
  set β := W2 (1 / 2)
  -- w is a combination of cos and sin on (0,1)
  have hwform : EqOn w (fun t => (α * Real.cos (a * t) - β * Real.sin (a * t)) / a) (Ioo 0 1) := by
    intro t ht
    have e1 : W1 t = α := hconst W1 hW1 t ht
    have e2 : W2 t = β := hconst W2 hW2 t ht
    simp only [W1, W2] at e1 e2
    have hsc := Real.sin_sq_add_cos_sq (a * t)
    field_simp
    linear_combination Real.cos (a * t) * e1 - Real.sin (a * t) * e2 - (w t * a) * hsc
  -- extend to the closed interval by continuity
  have hwc : ContinuousOn w (Icc 0 1) := hc.sub (by fun_prop)
  have hext : EqOn w (fun t => (α * Real.cos (a * t) - β * Real.sin (a * t)) / a) (Icc 0 1) :=
    hwform.of_subset_closure hwc (by fun_prop) Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  have hw0 : w 0 = 0 := by simp [hw, hg, h0]
  have hw1' : w 1 = 0 := by
    simp only [hw, hg, h1, mul_one]
    field_simp
    ring
  have h0e := hext (left_mem_Icc.2 zero_le_one)
  simp only [hw0, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero] at h0e
  have hα : α = 0 := by
    have := h0e.symm
    rwa [div_eq_zero_iff, or_iff_left hapos.ne'] at this
  have h1e := hext (right_mem_Icc.2 zero_le_one)
  simp only [hw1', mul_one, hα, zero_mul, zero_sub] at h1e
  have hβ : β = 0 := by
    have := h1e.symm
    rw [div_eq_zero_iff, or_iff_left hapos.ne', neg_eq_zero, mul_eq_zero, or_iff_left hs.ne']
      at this
    exact this
  intro t ht
  have hwt := hext ht
  rw [hα, hβ] at hwt
  simp only [zero_mul, sub_zero, zero_div] at hwt
  have hwt' : u t - g t = 0 := hwt
  change u t = g t
  linarith

/-- Sinusoidal form of a solution of `u'' + 2u = t` on a subinterval. -/
private theorem form_of_ode {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn u (Icc a b))
    (hd : DifferentiableOn ℝ u (Ioo a b)) (hd2 : DifferentiableOn ℝ (deriv u) (Ioo a b))
    (hode : ∀ t ∈ Ioo a b, deriv (deriv u) t + 2 * u t = t) :
    ∃ α β : ℝ, ∀ t ∈ Icc a b,
      u t = t / 2 + α * Real.cos (√2 * t) + β * Real.sin (√2 * t) := by
  have hk2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hkpos : 0 < √2 := by positivity
  set w : ℝ → ℝ := fun t => u t - t / 2 with hw
  have hw1 : ∀ t ∈ Ioo a b, HasDerivAt w (deriv u t - 1 / 2) t := by
    intro t ht
    have hu : HasDerivAt u (deriv u t) t :=
      (hd.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
    exact hu.sub ((hasDerivAt_id t).div_const 2)
  have hw2 : ∀ t ∈ Ioo a b, HasDerivAt (fun s => deriv u s - 1 / 2) (-2 * w t) t := by
    intro t ht
    have hu : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      (hd2.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
    have := hu.sub_const (1 / 2)
    convert this using 1
    simp only [hw]
    linarith [hode t ht]
  have hs1 : ∀ t, HasDerivAt (fun t : ℝ => Real.sin (√2 * t)) (√2 * Real.cos (√2 * t)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul √2).sin
    simpa [mul_comm] using this
  have hc1 : ∀ t, HasDerivAt (fun t : ℝ => Real.cos (√2 * t)) (-(√2 * Real.sin (√2 * t))) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul √2).cos
    simpa [mul_comm] using this
  set W1 : ℝ → ℝ := fun t =>
    w t * (√2 * Real.cos (√2 * t)) - (deriv u t - 1 / 2) * Real.sin (√2 * t)
  set W2 : ℝ → ℝ := fun t =>
    w t * (-(√2 * Real.sin (√2 * t))) - (deriv u t - 1 / 2) * Real.cos (√2 * t)
  have hW1 : ∀ t ∈ Ioo a b, HasDerivAt W1 0 t := by
    intro t ht
    have h := ((hw1 t ht).mul ((hc1 t).const_mul √2)).sub ((hw2 t ht).mul (hs1 t))
    have e : (deriv u t - 1 / 2) * (√2 * Real.cos (√2 * t)) +
        w t * (√2 * -(√2 * Real.sin (√2 * t))) -
        (-2 * w t * Real.sin (√2 * t) + (deriv u t - 1 / 2) * (√2 * Real.cos (√2 * t))) = 0 := by
      linear_combination (-(w t * Real.sin (√2 * t))) * hk2
    rw [e] at h
    exact h
  have hW2 : ∀ t ∈ Ioo a b, HasDerivAt W2 0 t := by
    intro t ht
    have hns : HasDerivAt (fun t => -(√2 * Real.sin (√2 * t)))
        (-(√2 * (√2 * Real.cos (√2 * t)))) t :=
      ((hs1 t).const_mul √2).fun_neg
    have h := ((hw1 t ht).mul hns).sub ((hw2 t ht).mul (hc1 t))
    have e : (deriv u t - 1 / 2) * -(√2 * Real.sin (√2 * t)) +
        w t * -(√2 * (√2 * Real.cos (√2 * t))) -
        (-2 * w t * Real.cos (√2 * t) + (deriv u t - 1 / 2) * -(√2 * Real.sin (√2 * t))) = 0 := by
      linear_combination (-(w t * Real.cos (√2 * t))) * hk2
    rw [e] at h
    exact h
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hconst : ∀ (W : ℝ → ℝ), (∀ t ∈ Ioo a b, HasDerivAt W 0 t) →
      ∀ t ∈ Ioo a b, W t = W ((a + b) / 2) := by
    intro W hW t ht
    have hdiff : DifferentiableOn ℝ W (Ioo a b) := fun x hx =>
      (hW x hx).differentiableAt.differentiableWithinAt
    have hzero : EqOn (deriv W) 0 (Ioo a b) := fun x hx => (hW x hx).deriv
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero ht hm
  set α := W1 ((a + b) / 2)
  set β := W2 ((a + b) / 2)
  have hwform : EqOn w (fun t => (α * Real.cos (√2 * t) - β * Real.sin (√2 * t)) / √2)
      (Ioo a b) := by
    intro t ht
    have e1 : W1 t = α := hconst W1 hW1 t ht
    have e2 : W2 t = β := hconst W2 hW2 t ht
    simp only [W1, W2] at e1 e2
    have hsc := Real.sin_sq_add_cos_sq (√2 * t)
    field_simp
    linear_combination Real.cos (√2 * t) * e1 - Real.sin (√2 * t) * e2 - (w t * √2) * hsc
  have hwc : ContinuousOn w (Icc a b) := hc.sub (by fun_prop)
  have hext : EqOn w (fun t => (α * Real.cos (√2 * t) - β * Real.sin (√2 * t)) / √2)
      (Icc a b) :=
    hwform.of_subset_closure hwc (by fun_prop) Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  refine ⟨α / √2, -(β / √2), fun t ht => ?_⟩
  have := hext ht
  simp only [hw] at this
  linear_combination this

open Filter Topology in
/-- Under the hypotheses of `rampForcing_sineSeries_hasSum`, `deriv u` is differentiable on
$(0, 1)$: Mathlib's `deriv` is `0` where `deriv u` is not differentiable, so the equation forces
$u(t) = t/2$ there, and every zero of $u(t) - t/2$ in $(0, 1)$ leads to a contradiction. -/
private theorem differentiableOn_deriv_of_rampForcing {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hd : DifferentiableOn ℝ u (Ioo 0 1))
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) (h0 : u 0 = 0)
    (h1 : u 1 = 0) :
    DifferentiableOn ℝ (deriv u) (Ioo 0 1) := by
  have sqrt2_lt_pi : √2 < π := by linarith [Real.sqrt_two_lt_three_halves, Real.pi_gt_three]
  have h2pos : 0 < √2 := by positivity
  have junk : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ DifferentiableAt ℝ (deriv u) t → u t = t / 2 := by
    intro t ht hnd
    have := hode t ht
    rw [deriv_zero_of_not_differentiableAt hnd] at this
    linarith
  have form : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ Ioo a b, u t ≠ t / 2) →
      ∃ α β : ℝ, ∀ t ∈ Icc a b,
        u t = t / 2 + α * Real.cos (√2 * t) + β * Real.sin (√2 * t) := by
    intro a b ha hab hb hz
    have hsub : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
    refine form_of_ode hab (hc.mono (Icc_subset_Icc ha hb)) (hd.mono hsub) ?_
      (fun t ht => hode t (hsub ht))
    intro t ht
    by_cases hnd : DifferentiableAt ℝ (deriv u) t
    · exact hnd.differentiableWithinAt
    · exact absurd (junk t (hsub ht) hnd) (hz t ht)
  intro t0 ht0
  by_cases hnd : DifferentiableAt ℝ (deriv u) t0
  · exact hnd.differentiableWithinAt
  exfalso
  have hz0 := junk t0 ht0 hnd
  set Z : Set ℝ := Icc 0 1 ∩ (fun t => u t - t / 2) ⁻¹' {0} with hZ
  have hZc : IsClosed Z := by
    apply ContinuousOn.preimage_isClosed_of_isClosed _ isClosed_Icc isClosed_singleton
    exact hc.sub (by fun_prop)
  have memZ : ∀ t, t ∈ Z ↔ t ∈ Icc (0 : ℝ) 1 ∧ u t = t / 2 := by
    intro t
    simp [Z, sub_eq_zero]
  have hbdd : BddAbove Z := ⟨1, fun t ht => ((memZ t).1 ht).1.2⟩
  have h0Z : (0 : ℝ) ∈ Z := (memZ 0).2 ⟨⟨le_rfl, zero_le_one⟩, by rw [h0]; norm_num⟩
  have hcZ : sSup Z ∈ Z := hZc.csSup_mem ⟨0, h0Z⟩ hbdd
  have ht0c : t0 ≤ sSup Z := le_csSup hbdd ((memZ t0).2 ⟨Ioo_subset_Icc_self ht0, hz0⟩)
  set c := sSup Z with hcdef
  obtain ⟨⟨hc0, hc1⟩, hucz⟩ := (memZ c).1 hcZ
  have hc1' : c < 1 := by
    rcases eq_or_lt_of_le hc1 with h | h
    · rw [h, h1] at hucz; norm_num at hucz
    · exact h
  have hcpos : 0 < c := lt_of_lt_of_le ht0.1 ht0c
  have hright : ∀ t ∈ Ioo c 1, u t ≠ t / 2 := by
    intro t ht hut
    have : t ≤ c := le_csSup hbdd ((memZ t).2 ⟨⟨by linarith [ht.1], ht.2.le⟩, hut⟩)
    linarith [ht.1]
  obtain ⟨α, β, hαβ⟩ := form c 1 hc0 hc1' le_rfl hright
  have eC : α * Real.cos (√2 * c) + β * Real.sin (√2 * c) = 0 := by
    have := hαβ c ⟨le_rfl, hc1⟩; linarith
  have e1 : 1 / 2 + α * Real.cos (√2 * 1) + β * Real.sin (√2 * 1) = 0 := by
    have := hαβ 1 ⟨hc1, le_rfl⟩; rw [h1] at this; linarith
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = β * Real.cos (√2 * c) - α * Real.sin (√2 * c) := ⟨_, rfl⟩
  have hFd : HasDerivAt (fun t => t / 2 + α * Real.cos (√2 * t) + β * Real.sin (√2 * t))
      (1 / 2 + √2 * γ) c := by
    have hs1 := ((hasDerivAt_id c).const_mul √2).sin
    have hc1 := ((hasDerivAt_id c).const_mul √2).cos
    have := (((hasDerivAt_id c).div_const 2).add (hc1.const_mul α)).add (hs1.const_mul β)
    convert this using 1
    · funext t; simp [id]
    · rw [hγdef]; simp only [id]; ring
  have hud : HasDerivAt u (deriv u c) c :=
    (hd.differentiableAt (Ioo_mem_nhds hcpos hc1')).hasDerivAt
  have hEq : u =ᶠ[𝓝[Ici c] c]
      (fun t => t / 2 + α * Real.cos (√2 * t) + β * Real.sin (√2 * t)) := by
    filter_upwards [Icc_mem_nhdsGE hc1'] with t ht using hαβ t ht
  have hFw : HasDerivWithinAt u (1 / 2 + √2 * γ) (Ici c) c :=
    hFd.hasDerivWithinAt.congr_of_eventuallyEq hEq (hαβ c ⟨le_rfl, hc1⟩)
  have hderiv : deriv u c = 1 / 2 + √2 * γ :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici c) hud.hasDerivWithinAt hFw
  have hγ : γ ≠ 0 := by
    intro hγ0
    rw [hγ0] at hγdef
    have hcs := Real.sin_sq_add_cos_sq (√2 * c)
    have hα : α = 0 := by
      linear_combination Real.cos (√2 * c) * eC + Real.sin (√2 * c) * hγdef - α * hcs
    have hβ : β = 0 := by
      linear_combination Real.sin (√2 * c) * eC - Real.cos (√2 * c) * hγdef - β * hcs
    rw [hα, hβ] at e1
    norm_num at e1
  have hzd : HasDerivAt (fun t => u t - t / 2) (√2 * γ) c := by
    have := hud.sub ((hasDerivAt_id c).div_const 2)
    rw [hderiv] at this
    convert this using 1
    · funext t; simp [id]
    · ring
  have hne := hzd.eventually_ne (mul_ne_zero h2pos.ne' hγ) (c := (0 : ℝ))
  have hleft : ∀ᶠ t in 𝓝[<] c, u t ≠ t / 2 := by
    have hsub : Iio c ⊆ ({c}ᶜ : Set ℝ) := fun t (ht : t < c) => ne_of_lt ht
    filter_upwards [nhdsWithin_mono c hsub hne] with t ht hut
    exact ht (by rw [hut]; ring)
  obtain ⟨l, hlc, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hleft
  have hlc' : l < c := hlc
  have hec : max l 0 < c := max_lt hlc' hcpos
  have he0 : 0 ≤ max l 0 := le_max_right _ _
  set Z' : Set ℝ := Z ∩ Icc 0 (max l 0) with hZ'
  have hZ'c : IsClosed Z' := hZc.inter isClosed_Icc
  have h0Z' : (0 : ℝ) ∈ Z' := ⟨h0Z, le_rfl, he0⟩
  have hbdd' : BddAbove Z' := ⟨max l 0, fun t ht => ht.2.2⟩
  have hc'Z : sSup Z' ∈ Z' := hZ'c.csSup_mem ⟨0, h0Z'⟩ hbdd'
  set c' := sSup Z' with hc'def
  obtain ⟨hc'Z0, hc'0, hc'e⟩ := hc'Z
  have hc'c : c' < c := lt_of_le_of_lt hc'e hec
  have hmid : ∀ t ∈ Ioo c' c, u t ≠ t / 2 := by
    intro t ht hut
    by_cases hte : t ≤ max l 0
    · have : t ≤ c' := le_csSup hbdd'
        ⟨(memZ t).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hut⟩, by linarith [ht.1], hte⟩
      linarith [ht.1]
    · push Not at hte
      exact hl ⟨lt_of_le_of_lt (le_max_left _ _) hte, ht.2⟩ hut
  obtain ⟨α', β', hαβ'⟩ := form c' c hc'0 hc'c hc1 hmid
  have huc' : u c' = c' / 2 := ((memZ c').1 hc'Z0).2
  have eA : α' * Real.cos (√2 * c') + β' * Real.sin (√2 * c') = 0 := by
    have := hαβ' c' ⟨le_rfl, hc'c.le⟩; linarith
  have eB : α' * Real.cos (√2 * c) + β' * Real.sin (√2 * c) = 0 := by
    have := hαβ' c ⟨hc'c.le, le_rfl⟩; linarith
  have hD : Real.sin (√2 * c - √2 * c') ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · rw [← mul_sub]; exact mul_pos h2pos (sub_pos.2 hc'c)
    · calc √2 * c - √2 * c' = √2 * (c - c') := by ring
        _ ≤ √2 * 1 := mul_le_mul_of_nonneg_left (by linarith) h2pos.le
        _ < π := by linarith
  have hα' : α' * Real.sin (√2 * c - √2 * c') = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin (√2 * c) * eA - Real.sin (√2 * c') * eB
  have hβ' : β' * Real.sin (√2 * c - √2 * c') = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos (√2 * c') * eB - Real.cos (√2 * c) * eA
  have hα'0 : α' = 0 := (mul_eq_zero.1 hα').resolve_right hD
  have hβ'0 : β' = 0 := (mul_eq_zero.1 hβ').resolve_right hD
  have hmidmem : (c' + c) / 2 ∈ Ioo c' c := ⟨by linarith, by linarith⟩
  apply hmid _ hmidmem
  rw [hαβ' _ (Ioo_subset_Icc_self hmidmem), hα'0, hβ'0]
  ring

/-- **Sine series for ramp forcing, with unconditional convergence.** Let $u$ be continuous on
$[0, 1]$ and differentiable on $(0, 1)$, with $u''(t) + 2u(t) = t$ for $0 < t < 1$ (where $u''$ is
`deriv (deriv u)`) and $u(0) = u(1) = 0$. Then for every $n$ the sine coefficient
$2\int_0^1 u(t)\sin(n\pi t)\,dt$ equals $\frac{2(-1)^{n+1}}{n\pi(2 - n^2\pi^2)}$ (both sides
are $0$ at $n = 0$), where $2 - n^2\pi^2 \ne 0$, and for every
$t \in [0, 1]$ the series
$\sum_{n \ge 1} \frac{2(-1)^{n+1}}{n\pi(2 - n^2\pi^2)} \sin(n\pi t)$ converges unconditionally to
$u(t)$. Twice differentiability on $(0, 1)$, the source setting, is not assumed: it follows from
the other hypotheses.

Source: derived here. -/
theorem rampForcing_sineSeries_hasSum {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hd : DifferentiableOn ℝ u (Ioo 0 1))
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) (h0 : u 0 = 0)
    (h1 : u 1 = 0) :
    (∀ n : ℕ,
      2 * ∫ t in (0 : ℝ)..1, u t * Real.sin (n * π * t) =
        2 * (-1) ^ (n + 1) / (n * π * (2 - n ^ 2 * π ^ 2))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun n : ℕ =>
      2 * (-1) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) * π * (2 - ((n + 1 : ℕ) : ℝ) ^ 2 * π ^ 2)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * t)) (u t) := by
  have hd2 := differentiableOn_deriv_of_rampForcing hc hd hode h0 h1
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, u t = g t := fun t ht =>
    eq_explicit_of_rampForcing hc hd hd2 hode h0 h1 t ht
  refine ⟨fun n => ?_, fun t ht => ?_⟩
  · have hcongr : ∫ t in (0 : ℝ)..1, u t * Real.sin (n * π * t) =
        ∫ t in (0 : ℝ)..1, (t / 2 - Real.sin (√2 * t) / (2 * Real.sin √2)) *
          Real.sin (n * π * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hu t ht, g]
    rw [hcongr, integral_g_mul_sin_half n, Real.cos_nat_mul_pi, pow_succ]
    ring
  · have h := hasSum_g t ht
    rw [← hu t ht] at h
    have h' := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, Real.sin_zero,
      mul_zero, sub_zero] at h'
    convert h' using 2 with n
    simp only [S, Int.cast_natCast]
    rw [Real.cos_nat_mul_pi, pow_succ (-1 : ℝ) (n + 1)]
    ring

open MathlibExt.Analysis.Series.RiemannRearrangementWanted in
/-- **Sine series for ramp forcing with zero endpoint values.** Let $u$ be continuous on $[0, 1]$
and differentiable on $(0, 1)$, with $u''(t) + 2u(t) = t$ for $0 < t < 1$ (where $u''$ is
`deriv (deriv u)`) and $u(0) = u(1) = 0$. Then the Fourier sine series of $u$ is
$\sum_{n \ge 1} \frac{2(-1)^{n+1}}{n\pi(2 - n^2\pi^2)} \sin(n\pi t)$ for $0 \le t \le 1$, where
$2 - n^2\pi^2 \ne 0$ for every $n$. That is, for every $n$ the sine coefficient
$2\int_0^1 u(t)\sin(n\pi t)\,dt$ equals $\frac{2(-1)^{n+1}}{n\pi(2 - n^2\pi^2)}$ (both sides are
$0$ at $n = 0$), and for every
$t \in [0, 1]$ the series converges in order to $u(t)$: its partial sums $\sum_{n=1}^{N}$ tend to
$u(t)$ as $N \to \infty$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.4.3, Example 4.4.3,
pp. 222–223)][lebl2026diffyqs] (not read; unverified), whose twice-differentiable setting is
the special case: differentiability of `deriv u` is not assumed here. It follows from
`MathlibExt.Analysis.Fourier.rampForcing_sineSeries_hasSum` by Mathlib's `HasSum.tendsto_sum_nat`
(unconditional convergence implies convergence in order). -/
theorem rampForcing_sineSeries {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hd : DifferentiableOn ℝ u (Ioo 0 1))
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) (h0 : u 0 = 0)
    (h1 : u 1 = 0) :
    (∀ n : ℕ,
      2 * ∫ t in (0 : ℝ)..1, u t * Real.sin (n * π * t) =
        2 * (-1) ^ (n + 1) / (n * π * (2 - n ^ 2 * π ^ 2))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, OrderedHasSum (fun n : ℕ =>
      2 * (-1) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) * π * (2 - ((n + 1 : ℕ) : ℝ) ^ 2 * π ^ 2)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * t)) (u t) :=
  have h := rampForcing_sineSeries_hasSum hc hd hode h0 h1
  ⟨h.1, fun t ht => (h.2 t ht).tendsto_sum_nat⟩

end MathlibExt.Analysis.Fourier

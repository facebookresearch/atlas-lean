/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier waves are orthonormal in a periodic box

Let $L > 0$ and let $T_L^3 = \mathbb{R}^3 / (L\mathbb{Z})^3$ be the periodic box of side $L$, with
the volume measure of the fundamental cube $[0, L)^3$, of total mass $V = L^3$. For momenta
$k, p \in (2\pi/L)\mathbb{Z}^3$ the normalized waves $b_k(x) = V^{-1/2} e^{i k \cdot x}$ satisfy
$\int_{T_L^3} \overline{b_k(x)} \, b_p(x) \, d^3x = \delta_{kp}$, and without the normalization
$\int_{T_L^3} e^{i (p - k) \cdot x} \, d^3x = V \delta_{kp}$. Both include zero momentum.

## Main statements

* `MathlibExt.Analysis.Fourier.boxWave_orthonormal`: the two integrals, for momenta
  $k = (2\pi/L) j$ and $p = (2\pi/L) h$ with $j, h \in \mathbb{Z}^3$.

## Implementation notes

A function on $T_L^3$ is an $L$-periodic function on $\mathbb{R}^3$, and integrating it over
$T_L^3$ with the volume measure of the fundamental cube is integrating it over the cube
$[0, L)^3$ (`Set.univ.pi fun _ => Set.Ico 0 L` in `Fin 3 → ℝ`) with Lebesgue measure. Momenta are
written $k = (2\pi/L) j$ with $j \in \mathbb{Z}^3$ (`Fin 3 → ℤ`); since $j \mapsto k$ is injective,
$\delta_{kp} = \delta_{jh}$. The dot product $k \cdot x$ is the real sum $\sum_m k_m x_m$, and
$V^{-1/2}$ is $(\sqrt{L^3})^{-1}$.

Mathlib's `UnitAddTorus.orthonormal_mFourier` states the orthonormality of the Fourier monomials on
the unit torus with its normalized Haar measure; the statement here is the box version, with the
volume measure, and the proof computes the integrals directly: the integral over the cube factors
into three one-dimensional integrals $\int_0^L e^{2\pi i n y / L} \, dy$, which equal $L$ for
$n = 0$ and $0$ otherwise.

## References

* [M. Dine, *Free Scalar Fields and Homework Set 1* (§1, the box integral between Eqs. (6) and
  (7); Eq. (3))][dineFreeScalar] (not read; unverified)
-/

@[expose] public section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Fourier

/-- **Fourier waves are orthonormal in a periodic box.** Let $L > 0$, and let $T_L^3$ be the
periodic box $\mathbb{R}^3 / (L\mathbb{Z})^3$ with the volume measure of the fundamental cube
$[0, L)^3$, of total mass $V = L^3$; a function on $T_L^3$ is an $L$-periodic function on
$\mathbb{R}^3$, and its integral over $T_L^3$ is its integral over the cube $[0, L)^3$ with
Lebesgue measure. Let $k, p \in (2\pi/L)\mathbb{Z}^3$, written $k = (2\pi/L) j$ and
$p = (2\pi/L) h$ with $j, h \in \mathbb{Z}^3$, so that $k = p$ exactly when $j = h$. Put
$b_k(x) = V^{-1/2} e^{i k \cdot x}$, and likewise $b_p$, where $k \cdot x = \sum_m k_m x_m$. Then
$\int_{T_L^3} \overline{b_k(x)} \, b_p(x) \, d^3x = \delta_{kp}$ and
$\int_{T_L^3} e^{i (p - k) \cdot x} \, d^3x = V \delta_{kp}$, where $\delta_{kp}$ is $1$ for
$k = p$ and $0$ otherwise. Both formulas include zero momentum.

Source: [M. Dine, *Free Scalar Fields and Homework Set 1* (§1, the box integral between Eqs. (6)
and (7); Eq. (3))][dineFreeScalar] (not read; unverified). The proof is derived here. -/
theorem boxWave_orthonormal {L : ℝ} (hL : 0 < L) (j h : Fin 3 → ℤ) :
    (∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
        starRingEnd ℂ ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ m, (2 * π * j m / L) * x m : ℝ) : ℂ))) *
          ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((∑ m, (2 * π * h m / L) * x m : ℝ) : ℂ)))) =
        (if j = h then 1 else 0) ∧
      (∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
        Complex.exp (Complex.I * ((∑ m, (2 * π * h m / L - 2 * π * j m / L) * x m : ℝ) : ℂ))) =
        (if j = h then ((L ^ 3 : ℝ) : ℂ) else 0) := by
  -- the one-dimensional integrals
  have h1d : ∀ n : ℤ, ∫ y in Ico (0 : ℝ) L, Complex.exp (Complex.I * ((2 * π * n / L : ℝ) * y)) =
      if n = 0 then (L : ℂ) else 0 := by
    intro n
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    split_ifs with hn
    · subst hn
      simp
    · have hc : Complex.I * ((2 * π * n / L : ℝ) : ℂ) ≠ 0 := by
        have : (2 * π * n / L : ℝ) ≠ 0 := by
          have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          positivity
        simpa [Complex.I_ne_zero] using this
      have h := integral_exp_mul_complex (a := 0) (b := L) hc
      have h' : (fun y : ℝ => Complex.exp (Complex.I * ((2 * π * n / L : ℝ) * y))) =
          fun y : ℝ => Complex.exp (Complex.I * ((2 * π * n / L : ℝ) : ℂ) * y) := by
        funext y
        ring_nf
      rw [h', h]
      have hper : Complex.exp (Complex.I * ((2 * π * n / L : ℝ) : ℂ) * L) = 1 := by
        have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
        have : Complex.I * ((2 * π * n / L : ℝ) : ℂ) * L = n * (2 * π * Complex.I) := by
          push_cast
          field_simp
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [hper]
      simp
  -- the integral over the cube factors into one-dimensional integrals
  have hbox : ∀ c : Fin 3 → ℤ, ∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
      Complex.exp (Complex.I * ((∑ m, (2 * π * c m / L) * x m : ℝ) : ℂ)) =
        if c = 0 then (L : ℂ) ^ 3 else 0 := by
    intro c
    have hprod : (fun x : Fin 3 → ℝ =>
        Complex.exp (Complex.I * ((∑ m, (2 * π * c m / L) * x m : ℝ) : ℂ))) =
        fun x => ∏ m, (fun (m : Fin 3) (y : ℝ) =>
          Complex.exp (Complex.I * ((2 * π * c m / L : ℝ) * y))) m (x m) := by
      funext x
      rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      simp only [Complex.ofReal_mul]
    rw [hprod, volume_pi, Measure.restrict_pi_pi]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ => ℝ)
      (fun (m : Fin 3) (y : ℝ) => Complex.exp (Complex.I * ((2 * π * c m / L : ℝ) * y)))]
    simp_rw [h1d]
    split_ifs with hc
    · subst hc
      simp
    · obtain ⟨m, hm⟩ : ∃ m, c m ≠ 0 := by
        by_contra hall
        exact hc (funext fun m => not_not.1 fun hne => hall ⟨m, hne⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
  -- the unnormalized integral
  have h2 : ∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
      Complex.exp (Complex.I * ((∑ m, (2 * π * h m / L - 2 * π * j m / L) * x m : ℝ) : ℂ)) =
        if j = h then ((L ^ 3 : ℝ) : ℂ) else 0 := by
    have hfun : (fun x : Fin 3 → ℝ =>
        Complex.exp (Complex.I * ((∑ m, (2 * π * h m / L - 2 * π * j m / L) * x m : ℝ) : ℂ))) =
        fun x => Complex.exp (Complex.I * ((∑ m, (2 * π * (h - j) m / L) * x m : ℝ) : ℂ)) := by
      funext x
      congr 3
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast [Pi.sub_apply]
      ring
    rw [hfun, hbox (h - j)]
    have hiff : h - j = 0 ↔ j = h := by
      rw [sub_eq_zero, eq_comm]
    simp only [hiff]
    push_cast
    rfl
  refine ⟨?_, h2⟩
  -- the normalized integral
  have hV : ((((√(L ^ 3))⁻¹ : ℝ) : ℂ)) * (((√(L ^ 3))⁻¹ : ℝ) : ℂ) = (((L ^ 3 : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hint : (fun x : Fin 3 → ℝ =>
      starRingEnd ℂ ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ m, (2 * π * j m / L) * x m : ℝ) : ℂ))) *
        ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ m, (2 * π * h m / L) * x m : ℝ) : ℂ)))) =
      fun x => (((L ^ 3 : ℝ) : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((∑ m, (2 * π * h m / L - 2 * π * j m / L) * x m : ℝ) : ℂ)) := by
    funext x
    have hsum : (∑ m, (2 * π * h m / L - 2 * π * j m / L) * x m : ℝ) =
        (∑ m, (2 * π * h m / L) * x m) - ∑ m, (2 * π * j m / L) * x m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← hV, hsum, Complex.ofReal_sub]
    rw [show Complex.I * (((∑ m, (2 * π * h m / L) * x m : ℝ) : ℂ) -
        ((∑ m, (2 * π * j m / L) * x m : ℝ) : ℂ)) =
        Complex.I * ((∑ m, (2 * π * h m / L) * x m : ℝ) : ℂ) +
          -Complex.I * ((∑ m, (2 * π * j m / L) * x m : ℝ) : ℂ) by ring, Complex.exp_add]
    ring
  rw [hint, integral_const_mul, h2]
  split_ifs with hjh
  · have : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hL 3).ne'
    field_simp
  · simp

end MathlibExt.Analysis.Fourier

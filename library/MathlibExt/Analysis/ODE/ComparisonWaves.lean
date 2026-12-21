/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Comparison waves of a potential

For a real function $q$ on $\mathbb{R}$ and a real number $\lambda$, this file defines the
comparison waves $w_\pm(x) = \exp(\pm i \int_0^x \sqrt{\lambda - q(y)}\,dy)$, where $\sqrt{t}$ is
the principal square root: the nonnegative root of $t \ge 0$, and $i\sqrt{-t}$ for $t < 0$.

## Main definitions

* `MathlibExt.Analysis.ODE.comparisonWave q lam σ`: the comparison wave $w_\sigma$ of $q$ at
  $\lambda$, for a sign $\sigma \in \{1, -1\}$.

## Implementation notes

* The sign is a unit $\sigma$ of $\mathbb{Z}$, so that one definition gives both waves:
  $w_+ = w_1$ and $w_- = w_{-1}$.
* The root is Mathlib's principal square root `Complex.sqrt` of the real number
  $\lambda - q(y)$; `Complex.sqrt_ofReal_of_nonneg` and `Complex.sqrt_ofReal_of_neg` give its
  values on real numbers. It is the square root that Teschl uses (§9.4, p. 238).
* The definition takes no hypothesis on $q$ or $\lambda$, and it is defined at every real $x$.
  Teschl defines the waves, written $u_{0,\pm}(\lambda, x)$, on the half-line $(0, \infty)$ for
  $\lambda > 0$ and a potential $q_2$ that is absolutely continuous on $[0, \infty)$, with
  $q_2' \in L^1(0, \infty)$ and $q_2(x) \to 0$ as $x \to \infty$ (§9.7, Lemma 9.37).
* The integral is Mathlib's oriented interval integral, which is $0$ when its integrand is not
  integrable on the interval between $0$ and $x$.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
  Operators* (§9.7, Lemma 9.37, (9.125), p. 252)][teschl2014mathematical]
-/

@[expose] public section

open scoped ComplexOrder

-- The principal square root of a nonnegative real number is its nonnegative root.
lemma Complex.sqrt_ofReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (t : ℂ) = (Real.sqrt t : ℂ) := by
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ht), Complex.ofReal_re]

-- The principal square root of a negative real number `t` is `i √(-t)`.
lemma Complex.sqrt_ofReal_of_neg {t : ℝ} (ht : t < 0) :
    Complex.sqrt (t : ℂ) = Complex.I * (Real.sqrt (-t) : ℂ) := by
  have h : (0 : ℂ) ≤ ((-t : ℝ) : ℂ) := Complex.zero_le_real.mpr (neg_nonneg.mpr ht.le)
  rw [← Complex.sqrt_ofReal_of_nonneg (neg_nonneg.mpr ht.le), ← Complex.sqrt_neg_of_nonneg h,
    Complex.ofReal_neg, neg_neg]

namespace MathlibExt.Analysis.ODE

/-- **Comparison waves of a potential.**
For a real function $q$ on $\mathbb{R}$, a real number $\lambda$ and a sign $\sigma \in \{1, -1\}$,
the comparison wave $w_\sigma : \mathbb{R} \to \mathbb{C}$ is

$$
w_\sigma(x) = \exp\left(\sigma i \int_0^x \sqrt{\lambda - q(y)}\,dy\right),
$$

where $i$ is the imaginary unit, $\exp$ is the complex exponential and $\sqrt{t}$ is the principal
square root of the real number $t$: the nonnegative root of $t$ when $t \ge 0$, and $i\sqrt{-t}$
when $t < 0$. The integral is oriented, $\int_0^x = -\int_x^0$ for $x < 0$, and it is read as $0$
when $y \mapsto \sqrt{\lambda - q(y)}$ is not integrable on the interval between $0$ and $x$. The
two waves $w_+$ and $w_-$ are $w_1$ and $w_{-1}$.

Source: introduced here, for the functions $u_{0,\pm}(\lambda, x)$ of [G. Teschl, *Mathematical
Methods in Quantum Mechanics* (§9.7, Lemma 9.37, (9.125), p. 252)][teschl2014mathematical], which
are defined there on the half-line $(0, \infty)$ for $\lambda > 0$, with $q_2$ in the role of $q$,
where $q_2$ is absolutely continuous on $[0, \infty)$, $q_2' \in L^1(0, \infty)$ and
$q_2(x) \to 0$ as $x \to \infty$.
-/
noncomputable def comparisonWave (q : ℝ → ℝ) (lam : ℝ) (σ : ℤˣ) (x : ℝ) : ℂ :=
  Complex.exp ((σ : ℤ) * Complex.I * ∫ y in (0 : ℝ)..x, Complex.sqrt ((lam - q y : ℝ) : ℂ))

-- Both waves equal `1` at the origin.
@[simp]
lemma comparisonWave_zero (q : ℝ → ℝ) (lam : ℝ) (σ : ℤˣ) : comparisonWave q lam σ 0 = 1 := by
  simp [comparisonWave]

-- The waves never vanish.
lemma comparisonWave_ne_zero (q : ℝ → ℝ) (lam : ℝ) (σ : ℤˣ) (x : ℝ) :
    comparisonWave q lam σ x ≠ 0 :=
  Complex.exp_ne_zero _

-- The waves of opposite signs are reciprocal: $w_{-\sigma}(x) w_\sigma(x) = 1$.
lemma comparisonWave_neg_mul (q : ℝ → ℝ) (lam : ℝ) (σ : ℤˣ) (x : ℝ) :
    comparisonWave q lam (-σ) x * comparisonWave q lam σ x = 1 := by
  rw [comparisonWave, comparisonWave, ← Complex.exp_add]
  simp

end MathlibExt.Analysis.ODE

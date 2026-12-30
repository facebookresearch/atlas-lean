/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.Numerical.RichardsonDifference
import MathlibExt.Analysis.Numerical.CenteredDifferenceRemainder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The best step of a centered difference with noisy values

The derivative of a function `f` at `x` is estimated from `n` pairs of noisy values at `x ± h`:
`ĝ = (1/n) ∑_i ((f(x+h) + ε_{(i,+)}) - (f(x-h) + ε_{(i,-)})) / (2h)` (`estimate`), where the noises
have mean `0` and variance `σ²` and are uncorrelated.  A small step drowns in the
noise, a large one is biased by the third derivative.

* `integral_sq_estimate_sub`: for `n > 0` and `h ≠ 0`, the mean squared error of `ĝ` around any `D`
  is exactly the squared error of the centered quotient plus `σ² / (2 n h²)`. If `f` is of class
  `C³` on `[x - h₀, x + h₀]` with `|f‴| ≤ M₃`, then for `0 < h ≤ h₀` the mean squared error around
  `f′(x)` is at most `E(h) = M₃² h⁴ / 36 + σ² / (2 n h²)` (`errorBound`).
* `best_step`: for `M₃, σ² > 0` and `n > 0`, the bound `E` is smallest over `h > 0` exactly at `h* =
  (9σ² / (n M₃²))^{1/6}`, where it equals `V = (3^{1/3} / 4) (M₃ σ²)^{2/3} n^{-2/3}`. If `h* ≤ h₀`,
  that is `n ≥ 9σ² / (M₃² h₀⁶)`, the estimate with step `h*` has mean squared error at most `V` for
  every such `f`. For the cubic `M₃ (y - x)³ / 6` the mean squared error equals `E(h)`, so no step
  `h > 0` guarantees less than `V` for all functions of class `C³` with `|f‴| ≤ M₃`.

The bias of the centered quotient is at most `M₃ h² / 6`
(`abs_centered_difference_sub_deriv_le`). The error is the bias plus `1/(2nh)` times a signed sum
of `2n` uncorrelated noises. With `u = h²`, `E = A u² + B / u` with `A = M₃² / 36` and
`B = σ² / (2n)`, and its distance to `V` is `A (u - u*)² (u + 2u*) / u` with
`u*³ = 9σ² / (n M₃²)`.

## References

* J. Kiefer and J. Wolfowitz, *Stochastic Estimation of the Maximum of a Regression Function*,
  Annals of Mathematical Statistics 23(3), 1952, 462–466 (not read; unverified)
* P. Glasserman, *Monte Carlo Methods in Financial Engineering*, Springer, 2004 (not read;
  unverified)
-/

@[expose] public section

open MeasureTheory Set Finset

namespace MetaMathlibExt.NoisyCenteredDifference

/-! ### The estimate -/

/-- **Average of noisy centered difference quotients.** Let $f : \mathbb R \to \mathbb R$, $x, h \in
\mathbb R$, $n \in \mathbb N$, and let $\varepsilon_{(i,+)}$ and $\varepsilon_{(i,-)}$, for $i = 1,
\dots, n$, be real functions on a set $\Omega$, the noises. At $\omega \in \Omega$ the estimate is
$\hat g_h(\omega) = \frac1n \sum_{i=1}^n \bigl((f(x + h) + \varepsilon_{(i,+)}(\omega)) - (f(x -
h) + \varepsilon_{(i,-)}(\omega))\bigr) / (2h)$, read as $0$ when $n = 0$ or $h = 0$.

Source: introduced here. -/
noncomputable def estimate {Ω : Type*} {n : ℕ} (f : ℝ → ℝ) (x h : ℝ)
    (ε : Fin n × Bool → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / n) * ∑ i, ((f (x + h) + ε (i, true) ω) - (f (x - h) + ε (i, false) ω)) / (2 * h)

/-- **Bound on the mean squared error of noisy centered differences.** For real numbers $M_3$,
$\sigma^2$ and $h$ and a natural number $n$, $E(h) = M_3^2 h^4 / 36 + \sigma^2 / (2 n h^2)$, where
the second term is read as $0$ when $n = 0$ or $h = 0$.

Source: introduced here. -/
noncomputable def errorBound (M₃ σ2 : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  M₃ ^ 2 * h ^ 4 / 36 + σ2 / (2 * n * h ^ 2)

/-! ### The mean squared error -/

-- The sign of the value at `x + h` (`true`) or at `x - h` (`false`).
private def sgn (b : Bool) : ℝ := if b then 1 else -1

-- The estimate minus `D` is the centered quotient minus `D` plus `1/(2nh)` times a signed sum
-- of the noises.
private theorem estimate_sub {Ω : Type*} {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (x h D : ℝ)
    (hh : h ≠ 0) (ε : Fin n × Bool → Ω → ℝ) (ω : Ω) :
    estimate f x h ε ω - D = (centeredDifference f x h - D) +
      1 / (2 * n * h) * ∑ k, sgn k.2 * ε k ω := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hS : ∑ k, sgn k.2 * ε k ω = ∑ i, (ε (i, true) ω - ε (i, false) ω) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sgn]
    ring
  rw [hS]
  simp only [estimate, centeredDifference]
  have e : ∀ i : Fin n, ((f (x + h) + ε (i, true) ω) - (f (x - h) + ε (i, false) ω)) / (2 * h) =
      (f (x + h) - f (x - h)) / (2 * h) + (ε (i, true) ω - ε (i, false) ω) / (2 * h) :=
    fun i ↦ by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

/-- **For $n$ pairs of values with centered, uncorrelated noises of variance $\sigma^2$ and a step
$h \ne 0$, the mean squared error of the average of the noisy centered quotients is the squared
error of the centered quotient plus $\sigma^2 / (2 n h^2)$.** Let $\mu$ be a probability measure on
$\Omega$ and $n > 0$, and let $\varepsilon_k$, for $k$ in a set of $2n$ indices $(i, s)$ with $1 \le
i \le n$ and a sign $s \in \{+, -\}$, be square integrable functions on $\Omega$ with $\int
\varepsilon_k \, d\mu = 0$, $\int \varepsilon_k^2 \, d\mu = \sigma^2$ and $\int \varepsilon_k
\varepsilon_l \, d\mu = 0$ for $k \ne l$. For $f : \mathbb{R} \to \mathbb{R}$ and real $x$ and $h
\ne 0$, let $$\hat g_h = \frac{1}{n} \sum_{i=1}^n \frac{\bigl(f(x + h) + \varepsilon_{(i,+)}\bigr) -
\bigl(f(x - h) + \varepsilon_{(i,-)}\bigr)}{2h}.$$

1. For every $f$, $x$, $h \ne 0$ and real $D$:
   $\int (\hat g_h - D)^2 \, d\mu = \Bigl(\frac{f(x + h) - f(x - h)}{2h} - D\Bigr)^2 +
   \frac{\sigma^2}{2 n h^2}$.
2. If $f$ is three times continuously differentiable on $[x - h_0, x + h_0]$ and
   $|f'''| \le M_3$ on $(x - h_0, x + h_0)$, then for $0 < h \le h_0$:
   $\int (\hat g_h - f'(x))^2 \, d\mu \le \frac{M_3^2 h^4}{36} + \frac{\sigma^2}{2 n h^2}$.

Source: item 1 is the decomposition of a mean squared error into the variance and the squared bias,
applied to $\hat g_h$ and $D$: Casella–Berger, equation (7.3.1) (not read; unverified); the variance
$\sigma^2 / (2 n h^2)$ of the average of the noises is derived here. Item 2 also follows from item 1
and the bound $h^2 M_3 / 6$ on the error of the centered difference quotient: D. Levy, *Introduction
to Numerical Analysis*, lecture notes (January 4, 2021), §5.1, formulas (5.4)–(5.5) (not read;
unverified). Centered differences of noisy values are used to move towards the maximum of a
regression function by J. Kiefer and J. Wolfowitz, *Stochastic Estimation of the Maximum of a
Regression Function*, Annals of Mathematical Statistics 23(3), 1952, 462–466 (not read; unverified),
who prove the convergence in probability of their scheme and leave the best choice of the steps as
an open problem, Section 4A, p. 466 (not read; unverified). Derived here: the proofs. -/
theorem integral_sq_estimate_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ε : Fin n × Bool → Ω → ℝ} {σ2 : ℝ}
    (hL : ∀ k, MemLp (ε k) 2 μ) (hmean : ∀ k, ∫ ω, ε k ω ∂μ = 0)
    (hvar : ∀ k, ∫ ω, ε k ω ^ 2 ∂μ = σ2) (hcov : ∀ k l, k ≠ l → ∫ ω, ε k ω * ε l ω ∂μ = 0) :
    (∀ (f : ℝ → ℝ) (x h D : ℝ), h ≠ 0 →
      ∫ ω, (estimate f x h ε ω - D) ^ 2 ∂μ =
        (centeredDifference f x h - D) ^ 2 + σ2 / (2 * n * h ^ 2)) ∧
    ∀ (f : ℝ → ℝ) (x h₀ M₃ : ℝ), ContDiffOn ℝ 3 f (Icc (x - h₀) (x + h₀)) →
      (∀ y ∈ Ioo (x - h₀) (x + h₀), |iteratedDeriv 3 f y| ≤ M₃) →
      ∀ h, 0 < h → h ≤ h₀ →
        ∫ ω, (estimate f x h ε ω - deriv f x) ^ 2 ∂μ ≤ errorBound M₃ σ2 n h := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hint : ∀ k, Integrable (ε k) μ := fun k ↦ (hL k).integrable one_le_two
  have hint2 : ∀ k l, Integrable (fun ω ↦ ε k ω * ε l ω) μ :=
    fun k l ↦ (hL k).integrable_mul (hL l)
  -- The signed sum of the noises: mean `0`, second moment `2 n σ²`.
  set S : Ω → ℝ := fun ω ↦ ∑ k, sgn k.2 * ε k ω
  have hSint : Integrable S μ := integrable_finsetSum _ fun k _ ↦ (hint k).const_mul _
  have hS2 : ∀ ω, S ω ^ 2 = ∑ k, ∑ l, sgn k.2 * sgn l.2 * (ε k ω * ε l ω) := fun ω ↦ by
    simp only [S, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hS2int : Integrable (fun ω ↦ S ω ^ 2) μ := by
    simp only [hS2]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (hint2 k l).const_mul _
  have hSmean : ∫ ω, S ω ∂μ = 0 := by
    simp only [S]
    rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
    simp [integral_const_mul, hmean]
  have hsgn : ∀ b : Bool, sgn b * sgn b = 1 := fun b ↦ by cases b <;> simp [sgn]
  have hSvar : ∫ ω, S ω ^ 2 ∂μ = 2 * n * σ2 := by
    simp only [hS2]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (hint2 k l).const_mul _]
    have inner : ∀ k : Fin n × Bool, ∫ ω, ∑ l, sgn k.2 * sgn l.2 * (ε k ω * ε l ω) ∂μ = σ2 := by
      intro k
      rw [integral_finsetSum _ fun l _ ↦ (hint2 k l).const_mul _]
      simp only [integral_const_mul]
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by rw [hcov k l (Ne.symm hl), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      rw [hsgn, one_mul]
      simpa [sq] using hvar k
    simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have exact_formula : ∀ (f : ℝ → ℝ) (x h D : ℝ), h ≠ 0 →
      ∫ ω, (estimate f x h ε ω - D) ^ 2 ∂μ =
        (centeredDifference f x h - D) ^ 2 + σ2 / (2 * n * h ^ 2) := by
    intro f x h D hh
    set b := centeredDifference f x h - D
    set c := 1 / (2 * n * h)
    have e : ∀ ω, (estimate f x h ε ω - D) ^ 2 =
        b ^ 2 + 2 * b * c * S ω + c ^ 2 * S ω ^ 2 := fun ω ↦ by
      rw [estimate_sub hn f x h D hh ε ω]
      ring
    simp only [e]
    have i1 : Integrable (fun ω ↦ b ^ 2 + 2 * b * c * S ω) μ :=
      (integrable_const _).add (hSint.const_mul _)
    have i2 : Integrable (fun ω ↦ c ^ 2 * S ω ^ 2) μ := hS2int.const_mul _
    have i3 : Integrable (fun ω ↦ 2 * b * c * S ω) μ := hSint.const_mul _
    rw [integral_add i1 i2, integral_add (integrable_const _) i3, integral_const_mul,
      integral_const_mul, hSmean, hSvar]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
    simp only [c]
    field_simp
  refine ⟨exact_formula, fun f x h₀ M₃ hf hM h hh hhh ↦ ?_⟩
  rw [exact_formula f x h (deriv f x) hh.ne', errorBound]
  -- The bias bound of the centered quotient.
  have hb : |centeredDifference f x h - deriv f x| ≤ h ^ 2 / 6 * M₃ :=
    abs_centered_difference_sub_deriv_le hh
      (hf.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (fun y hy ↦ hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hb2 : (centeredDifference f x h - deriv f x) ^ 2 ≤ (h ^ 2 / 6 * M₃) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have : (h ^ 2 / 6 * M₃) ^ 2 = M₃ ^ 2 * h ^ 4 / 36 := by ring
  linarith

/-! ### The best step -/

-- The closed form of the least value: with `u* = (9σ²/(nM₃²))^{1/3}`,
-- `(3^{1/3}/4) (M₃σ²)^{2/3} n^{-2/3} = M₃² u*² / 12`, by comparing cubes.
private theorem bestValue_eq {M₃ σ2 : ℝ} {n : ℕ} (hM : 0 < M₃) (hσ : 0 < σ2) (hn : 0 < n) :
    3 ^ (1 / 3 : ℝ) / 4 * (M₃ * σ2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) =
      M₃ ^ 2 * ((9 * σ2 / (n * M₃ ^ 2)) ^ (1 / 3 : ℝ)) ^ 2 / 12 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx : 0 < 9 * σ2 / (n * M₃ ^ 2) := by positivity
  have hMσ : 0 < M₃ * σ2 := mul_pos hM hσ
  -- Cubes of the powers.
  have c1 : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have c2 : ((M₃ * σ2) ^ (2 / 3 : ℝ)) ^ 3 = (M₃ * σ2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMσ.le]; norm_num
  have c3 : ((n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 3 = 1 / (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
      show (-(2 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hn'.le,
      Real.rpow_two, one_div]
  set u := (9 * σ2 / (n * M₃ ^ 2)) ^ (1 / 3 : ℝ)
  have c4 : u ^ 3 = 9 * σ2 / (n * M₃ ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  refine (pow_left_inj₀ (by positivity) (by positivity) (three_ne_zero)).1 ?_
  rw [mul_pow, mul_pow, div_pow, c1, c2, c3,
    show (M₃ ^ 2 * u ^ 2 / 12) ^ 3 = M₃ ^ 6 * (u ^ 3) ^ 2 / 1728 by ring, c4]
  field_simp
  ring

-- The derivatives of the cubic `M₃ (y - x)³ / 6`.
private theorem cubic_deriv (M₃ x : ℝ) :
    deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) = (fun y ↦ M₃ * (y - x) ^ 2 / 2) ∧
    deriv (fun y ↦ M₃ * (y - x) ^ 2 / 2) = (fun y ↦ M₃ * (y - x)) ∧
    deriv (fun y ↦ M₃ * (y - x)) = fun _ ↦ M₃ := by
  refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩
  · have h := ((((hasDerivAt_id y).sub_const x).pow 3).const_mul M₃).div_const 6
    exact (h.congr_deriv (by simp only [id]; push_cast; ring)).deriv
  · have h := ((((hasDerivAt_id y).sub_const x).pow 2).const_mul M₃).div_const 2
    exact (h.congr_deriv (by simp only [id]; push_cast; ring)).deriv
  · have h := ((hasDerivAt_id y).sub_const x).const_mul M₃
    exact (h.congr_deriv (mul_one M₃)).deriv

/-- **The step that minimizes the worst-case bound is of order $n^{-1/6}$, and the guaranteed mean
squared error is then of order $n^{-2/3}$.** Let $M_3 > 0$, $\sigma^2 > 0$ and $n > 0$, and let
$E(h) = \frac{M_3^2 h^4}{36} + \frac{\sigma^2}{2 n h^2}$, $V = \frac{3^{1/3}}{4} (M_3
\sigma^2)^{2/3} n^{-2/3}$ and $h^* = \bigl(9 \sigma^2 / (n M_3^2)\bigr)^{1/6}$. A noise model is a
probability measure $\mu$ on $\Omega$ with $n$ pairs of square integrable, centered, uncorrelated
noises of variance $\sigma^2$: functions $\varepsilon_{(i,s)}$ on $\Omega$, for $1 \le i \le n$ and
a sign $s \in \{+, -\}$, with $\int \varepsilon_k \, d\mu = 0$, $\int \varepsilon_k^2 \, d\mu =
\sigma^2$ and $\int \varepsilon_k \varepsilon_l \, d\mu = 0$ for $k \ne l$. For $f : \mathbb{R} \to
\mathbb{R}$ and real $x$ and $h \ne 0$, let $$\hat g_h = \frac{1}{n} \sum_{i=1}^n \frac{\bigl(f(x +
h) + \varepsilon_{(i,+)}\bigr) - \bigl(f(x - h) + \varepsilon_{(i,-)}\bigr)}{2h}.$$

1. For every $h > 0$: $V \le E(h)$, with equality if and only if $h = h^*$.
2. For every $h_0 > 0$: $h^* \le h_0$ if and only if $n \ge 9 \sigma^2 / (M_3^2 h_0^6)$.
3. For every noise model: if $f$ is three times continuously differentiable on
   $[x - h_0, x + h_0]$, $|f'''| \le M_3$ on $(x - h_0, x + h_0)$ and $h^* \le h_0$, then
   $\int (\hat g_{h^*} - f'(x))^2 \, d\mu \le V$.
4. Let $G(y) = M_3 (y - x)^3 / 6$. Then $G$ is three times continuously differentiable, $G''' = M_3$
   and $G'(x) = 0$, and for every noise model, $f = G$ and every $h > 0$:
   $\int (\hat g_h - G'(x))^2 \, d\mu = E(h)$ and $V \le \int (\hat g_h - G'(x))^2 \, d\mu$. So no
   step $h > 0$ guarantees a mean squared error below $V$ for all three times continuously
   differentiable functions with $|f'''| \le M_3$.

Source: the orders $n^{-1/6}$ of the best step and $n^{-2/3}$ of the mean squared error for centered
differences of noisy values are known, for instance from P. Glasserman, *Monte Carlo Methods in
Financial Engineering*, Springer, 2004 (not read; unverified). Derived here: the constants $V$ and
$h^*$, the condition on $n$ in item 2 and the worst case of item 4, with their proofs. -/
theorem best_step {Ω : Type*} [MeasurableSpace Ω] {M₃ σ2 : ℝ} {n : ℕ} (hM : 0 < M₃)
    (hσ : 0 < σ2) (hn : 0 < n) :
    (∀ h, 0 < h →
      3 ^ (1 / 3 : ℝ) / 4 * (M₃ * σ2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤
        errorBound M₃ σ2 n h ∧
      (errorBound M₃ σ2 n h =
          3 ^ (1 / 3 : ℝ) / 4 * (M₃ * σ2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) ↔
        h = (9 * σ2 / (n * M₃ ^ 2)) ^ (1 / 6 : ℝ))) ∧
    (∀ h₀, 0 < h₀ →
      ((9 * σ2 / (n * M₃ ^ 2)) ^ (1 / 6 : ℝ) ≤ h₀ ↔ 9 * σ2 / (M₃ ^ 2 * h₀ ^ 6) ≤ n)) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : Fin n × Bool → Ω → ℝ),
      (∀ k, MemLp (ε k) 2 μ) → (∀ k, ∫ ω, ε k ω ∂μ = 0) → (∀ k, ∫ ω, ε k ω ^ 2 ∂μ = σ2) →
      (∀ k l, k ≠ l → ∫ ω, ε k ω * ε l ω ∂μ = 0) →
      ∀ (f : ℝ → ℝ) (x h₀ : ℝ), ContDiffOn ℝ 3 f (Icc (x - h₀) (x + h₀)) →
        (∀ y ∈ Ioo (x - h₀) (x + h₀), |iteratedDeriv 3 f y| ≤ M₃) →
        (9 * σ2 / (n * M₃ ^ 2)) ^ (1 / 6 : ℝ) ≤ h₀ →
        ∫ ω, (estimate f x ((9 * σ2 / (n * M₃ ^ 2)) ^ (1 / 6 : ℝ)) ε ω - deriv f x) ^ 2 ∂μ ≤
          3 ^ (1 / 3 : ℝ) / 4 * (M₃ * σ2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
    ∀ x : ℝ, ContDiff ℝ 3 (fun y ↦ M₃ * (y - x) ^ 3 / 6) ∧
      (∀ y, iteratedDeriv 3 (fun y ↦ M₃ * (y - x) ^ 3 / 6) y = M₃) ∧
      deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) x = 0 ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : Fin n × Bool → Ω → ℝ),
        (∀ k, MemLp (ε k) 2 μ) → (∀ k, ∫ ω, ε k ω ∂μ = 0) → (∀ k, ∫ ω, ε k ω ^ 2 ∂μ = σ2) →
        (∀ k l, k ≠ l → ∫ ω, ε k ω * ε l ω ∂μ = 0) → ∀ h, 0 < h →
          ∫ ω, (estimate (fun y ↦ M₃ * (y - x) ^ 3 / 6) x h ε ω -
              deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) x) ^ 2 ∂μ = errorBound M₃ σ2 n h ∧
          3 ^ (1 / 3 : ℝ) / 4 * (M₃ * σ2) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤
            ∫ ω, (estimate (fun y ↦ M₃ * (y - x) ^ 3 / 6) x h ε ω -
              deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) x) ^ 2 ∂μ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set z := 9 * σ2 / (n * M₃ ^ 2) with hzdef
  have hz : 0 < z := by positivity
  set u := z ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hz _
  have hu3 : u ^ 3 = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
  have hstar : (z ^ (1 / 6 : ℝ)) ^ 2 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num; rfl
  have hstar6 : (z ^ (1 / 6 : ℝ)) ^ 6 = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
  have hstar0 : 0 < z ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hz _
  rw [bestValue_eq hM hσ hn]
  -- The gap: `errorBound h - M₃² u² / 12 = (M₃² / 36) (h² - u)² (h² + 2u) / h²`.
  have gap : ∀ h, 0 < h → errorBound M₃ σ2 n h - M₃ ^ 2 * u ^ 2 / 12 =
      M₃ ^ 2 / 36 * (h ^ 2 - u) ^ 2 * (h ^ 2 + 2 * u) / h ^ 2 := by
    intro h hh
    have hσz : σ2 = z * n * M₃ ^ 2 / 9 := by rw [hzdef]; field_simp
    simp only [errorBound]
    rw [hσz, ← hu3]
    field_simp
    ring
  have part1 : ∀ h, 0 < h → M₃ ^ 2 * u ^ 2 / 12 ≤ errorBound M₃ σ2 n h ∧
      (errorBound M₃ σ2 n h = M₃ ^ 2 * u ^ 2 / 12 ↔ h = z ^ (1 / 6 : ℝ)) := by
    intro h hh
    have hg := gap h hh
    have hnn : 0 ≤ M₃ ^ 2 / 36 * (h ^ 2 - u) ^ 2 * (h ^ 2 + 2 * u) / h ^ 2 := by positivity
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
    · have h0 : M₃ ^ 2 / 36 * (h ^ 2 - u) ^ 2 * (h ^ 2 + 2 * u) / h ^ 2 = 0 := by linarith
      have hpos : 0 < M₃ ^ 2 / 36 * (h ^ 2 + 2 * u) / h ^ 2 := by positivity
      have h1 : (h ^ 2 - u) ^ 2 = 0 := by
        have : M₃ ^ 2 / 36 * (h ^ 2 - u) ^ 2 * (h ^ 2 + 2 * u) / h ^ 2 =
            (M₃ ^ 2 / 36 * (h ^ 2 + 2 * u) / h ^ 2) * (h ^ 2 - u) ^ 2 := by ring
        rw [this] at h0
        exact (mul_eq_zero.1 h0).resolve_left hpos.ne'
      have h2 : h ^ 2 = (z ^ (1 / 6 : ℝ)) ^ 2 := by
        rw [hstar]; linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h1]
      exact (pow_left_inj₀ hh.le hstar0.le two_ne_zero).1 h2
    · rw [heq] at hg ⊢
      rw [hstar, sub_self] at hg
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        zero_div] at hg
      linarith
  -- The condition `h* ≤ h₀` in terms of `n`.
  have hcond : ∀ h₀, 0 < h₀ → (z ^ (1 / 6 : ℝ) ≤ h₀ ↔ 9 * σ2 / (M₃ ^ 2 * h₀ ^ 6) ≤ n) := by
    intro h₀ hh₀
    rw [← pow_le_pow_iff_left₀ hstar0.le hh₀.le (by norm_num : (6 : ℕ) ≠ 0), hstar6, hzdef,
      div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  -- The cubic.
  have hcube : ∀ x : ℝ, ContDiff ℝ 3 (fun y ↦ M₃ * (y - x) ^ 3 / 6) ∧
      (∀ y, iteratedDeriv 3 (fun y ↦ M₃ * (y - x) ^ 3 / 6) y = M₃) ∧
      deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) x = 0 := by
    intro x
    obtain ⟨d1, d2, d3⟩ := cubic_deriv M₃ x
    refine ⟨(contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 3)).div_const 6,
      fun y ↦ ?_, by rw [d1]; simp⟩
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, d1, d2, d3]
  refine ⟨part1, hcond, fun μ _ ε hL hmean hvar hcov f x h₀ hf hMf hle ↦ ?_,
    fun x ↦ ⟨(hcube x).1, (hcube x).2.1, (hcube x).2.2, fun μ _ ε hL hmean hvar hcov h hh ↦ ?_⟩⟩
  · have hb := (integral_sq_estimate_sub hn hL hmean hvar hcov).2 f x h₀ M₃ hf hMf
      (z ^ (1 / 6 : ℝ)) hstar0 hle
    rw [(part1 _ hstar0).2.2 rfl] at hb
    exact hb
  · have hform := (integral_sq_estimate_sub hn hL hmean hvar hcov).1
      (fun y ↦ M₃ * (y - x) ^ 3 / 6) x h (deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) x) hh.ne'
    have e : ∫ ω, (estimate (fun y ↦ M₃ * (y - x) ^ 3 / 6) x h ε ω -
        deriv (fun y ↦ M₃ * (y - x) ^ 3 / 6) x) ^ 2 ∂μ = errorBound M₃ σ2 n h := by
      rw [hform, (hcube x).2.2, errorBound, centeredDifference]
      congr 1
      field_simp
      ring
    exact ⟨e, e ▸ (part1 h hh).1⟩

end MetaMathlibExt.NoisyCenteredDifference

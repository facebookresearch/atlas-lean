/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational

/-!
# Counterexamples to interchanging limits

Uniform convergence does not preserve differentiability or limits of derivatives, uniform limits
of nowhere continuous functions can be continuous, even for continuous functions on the unit
interval pointwise convergence to zero permits integrals that increase without bound or alternate
between $-1$ and $1$, and uniform convergence does not pass through improper integrals.
The bounded-interval integral examples use the polynomials $x(1-x)^n$, whose integral over
$[0,1]$ is $1/((n+1)(n+2))$.
-/

public section

open Filter Set Topology MeasureTheory intervalIntegral

namespace Real

/-- **Differentiable functions with a nondifferentiable uniform limit.** There are functions
$f_n:\mathbb R\to\mathbb R$, each differentiable everywhere, and $f:\mathbb R\to\mathbb R$
such that $f_n\to f$ uniformly on $[-1,1]$ while $f$ is not differentiable at $0$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.1, p. 243, https://www.jirka.org/ra/. The exercise asks for differentiability on the interval.
The square-root family in the hint, indexed here by $n+1$, is differentiable on the whole real
line. -/
theorem exists_differentiable_tendstoUniformlyOn_not_differentiableAt :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, Differentiable ℝ (f n)) ∧
      TendstoUniformlyOn f g atTop (Icc (-1) 1) ∧ ¬ DifferentiableAt ℝ g 0 := by
  refine ⟨fun n x ↦ √(x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2), fun x ↦ |x|, fun n x ↦ ?_, ?_,
    not_differentiableAt_abs_zero⟩
  · have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) x).sqrt
      (by positivity)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn x _
    have hc : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hcN : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hlow : |x| ≤ √(x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by nlinarith)
    have hup : √(x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) ≤ |x| + 1 / ((n : ℝ) + 1) := by
      rw [← sqrt_sq (add_nonneg (abs_nonneg x) hc)]
      exact sqrt_le_sqrt (by nlinarith [sq_abs x, abs_nonneg x])
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

/-- **A uniform limit whose derivative is not the limit of the derivatives.** For $n\ge1$ let
$f_n(x)=x^n/n$, and put $f_0=0$. The functions $f_n$ converge uniformly to $0$ on $[0,1]$, the
derivatives $f_n'(1)$ converge to $1$, and the derivative of the limit function $0$ at $1$ is $0$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.2, p. 243, https://www.jirka.org/ra/. The exercise asks to find the limit and to show the
derivative limits differ. Their numerical values, and the extra initial term, are derived here. -/
theorem tendstoUniformlyOn_pow_div_and_tendsto_deriv :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x ^ n / n) 0 atTop (Icc 0 1) ∧
      Tendsto (fun n : ℕ ↦ deriv (fun x : ℝ ↦ x ^ n / n) 1) atTop (𝓝 1) ∧
      deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by
  refine ⟨?_, ?_, deriv_const _ _⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn x hx
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_div, abs_of_pos hn0,
      abs_of_nonneg (pow_nonneg hx.1 _)]
    calc x ^ n / n ≤ 1 / n := by
          gcongr
          exact pow_le_one₀ hx.1 hx.2
      _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      _ < ε := hN
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [deriv_div_const, deriv_pow_field, one_pow, mul_one, div_self hn0]

/-- **Uniform limits of nowhere continuous functions can be continuous.** There are functions
$f_n:\mathbb R\to\mathbb R$ such that each restriction $f_n|_{[0,1]}$ is discontinuous at every
point of $[0,1]$, together with a function $f$ continuous on $[0,1]$ such that $f_n\to f$
uniformly on $[0,1]$. So the statement that a uniform limit of everywhere discontinuous
functions on $[0,1]$ is everywhere discontinuous is false.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.6, p. 243, https://www.jirka.org/ra/. The everywhere-continuous limit is a stronger
counterexample derived here. -/
theorem exists_nowhere_continuous_tendstoUniformlyOn_continuous :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ¬ ContinuousWithinAt (f n) (Icc 0 1) x) ∧
      TendstoUniformlyOn f g atTop (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) := by
  let D : ℝ → ℝ := (range ((↑) : ℚ → ℝ)).indicator 1
  refine ⟨fun n x ↦ 1 / ((n : ℝ) + 1) * D x, 0, fun n x hx hc ↦ ?_, ?_, continuousOn_const⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc (1 / ((n : ℝ) + 1) / 2) (by positivity)
    have hab : max (x - δ) 0 < min (x + δ) 1 :=
      max_lt (lt_min (by linarith) (by linarith [hx.2])) (lt_min (by linarith [hx.1]) one_pos)
    have mem : ∀ z : ℝ, max (x - δ) 0 < z → z < min (x + δ) 1 →
        z ∈ Icc (0 : ℝ) 1 ∧ dist z x < δ := by
      intro z hz1 hz2
      rw [max_lt_iff] at hz1
      rw [lt_min_iff] at hz2
      refine ⟨⟨hz1.2.le, hz2.2.le⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
    obtain ⟨y, hy, hy1, hy2⟩ := exists_irrational_btwn hab
    have h1 := hδ' (mem r hr1 hr2).1 (mem r hr1 hr2).2
    have h2 := hδ' (mem y hy1 hy2).1 (mem y hy1 hy2).2
    have hDr : D r = 1 := indicator_of_mem (mem_range_self r) _
    have hDy : D y = 0 := indicator_of_notMem hy _
    simp only [hDr, hDy, mul_one, mul_zero] at h1 h2
    have := dist_triangle_right (1 / ((n : ℝ) + 1)) 0 (1 / ((n : ℝ) + 1) * D x)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at this
    linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn x _
    have hD : |D x| ≤ 1 := by
      by_cases h : x ∈ range ((↑) : ℚ → ℝ)
      · simp [D, indicator_of_mem h]
      · simp [D, indicator_of_notMem h]
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    calc 1 / ((n : ℝ) + 1) * |D x| ≤ 1 / ((n : ℝ) + 1) * 1 := by gcongr
      _ ≤ 1 / ((N : ℝ) + 1) := by
          rw [mul_one]
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn 1)
      _ < ε := hN

/-- The polynomial `x (1 - x) ^ n`. -/
private noncomputable def bump (n : ℕ) (x : ℝ) : ℝ := x * (1 - x) ^ n

private theorem continuous_bump (n : ℕ) : Continuous (bump n) := by
  unfold bump; fun_prop

private theorem bump_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ bump n x :=
  mul_nonneg hx.1 (pow_nonneg (by linarith [hx.2]) _)

private theorem integral_bump (n : ℕ) :
    ∫ x in (0 : ℝ)..1, bump n x = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  let F (x : ℝ) : ℝ := (1 - x) ^ (n + 2) / ((n : ℝ) + 2) - (1 - x) ^ (n + 1) / ((n : ℝ) + 1)
  have hF : ∀ x, HasDerivAt F (bump n x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 := ((h1.pow (n + 2)).div_const ((n : ℝ) + 2)).sub
      ((h1.pow (n + 1)).div_const ((n : ℝ) + 1))
    convert h2 using 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [bump, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) ((continuous_bump n).intervalIntegrable 0 1)]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [F, sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero, one_pow]
  field_simp
  ring

/-- Polynomial growth is beaten by the geometric factor of the bump on `[0, 1]`. -/
private theorem tendsto_cube_mul_bump {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * bump n x) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0
    simp [bump]
  have hr : |1 - x| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hx.2]
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hr).const_mul 8
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by
    have := bump_nonneg (n := n) hx; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
  have hr0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith [hx.2]) _
  calc ((n : ℝ) + 1) ^ 3 * bump n x = ((n : ℝ) + 1) ^ 3 * (1 - x) ^ n * x := by
        unfold bump; ring
    _ ≤ 8 * (n : ℝ) ^ 3 * (1 - x) ^ n * 1 := by
        gcongr
        exact hx.2
    _ = 8 * ((n : ℝ) ^ 3 * (1 - x) ^ n) := by ring

private theorem tendsto_coeff_mul_bump {c : ℕ → ℝ}
    (hc : ∀ n, |c n| ≤ 2 * ((n : ℝ) + 1) ^ 3) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ c n * bump n x) atTop (𝓝 0) := by
  have hlim := (tendsto_cube_mul_bump hx).const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg hx), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc n) (bump_nonneg hx)

/-- **Pointwise convergence to zero with unbounded $L^1$ norms.** There are continuous functions
$f_n$ on $[0,1]$ with $f_n(x)\to0$ for every $x\in[0,1]$ but $\int_0^1|f_n|\to\infty$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.9, p. 244, https://www.jirka.org/ra/; the exercise asks for Riemann integrable functions, and
continuous ones are chosen here. -/
theorem exists_tendsto_zero_integral_abs_tendsto_atTop :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (f n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, |f n x|) atTop atTop := by
  refine ⟨fun n x ↦ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * bump n x,
    fun n ↦ (continuous_const.mul (continuous_bump n)).continuousOn,
    fun x hx ↦ tendsto_coeff_mul_bump (fun n ↦ ?_) hx, ?_⟩
  · rw [abs_of_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  · have heq : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, |((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * bump n x| =
        (n : ℝ) + 1 := by
      intro n
      rw [integral_congr (g := fun x ↦ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * bump n x)
        (fun x hx ↦ ?_), intervalIntegral.integral_const_mul, integral_bump]
      · field_simp
      · rw [uIcc_of_le zero_le_one] at hx
        exact abs_of_nonneg (mul_nonneg (by positivity) (bump_nonneg hx))
    simp_rw [heq]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- **Pointwise convergence to zero with integrals increasing without bound, or alternating.**
(a) There are continuous functions $f_n$ on $[0,1]$ with $f_n(x)\to0$ for every $x\in[0,1]$
whose integrals $\int_0^1 f_n$ form a strictly increasing sequence tending to $\infty$.
(b) There are continuous functions $f_n$ on $[0,1]$ with $f_n(x)\to0$ for every $x\in[0,1]$
whose integrals form the sequence $-1,1,-1,1,\ldots$, that is, $\int_0^1f_n=(-1)^{n+1}$ for
$n\ge0$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.12, p. 244, https://www.jirka.org/ra/; the exercise asks for Riemann integrable functions, and
continuous ones are chosen here. -/
theorem exists_tendsto_zero_integrals_unbounded_and_alternating :
    (∃ f : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (f n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      StrictMono (fun n ↦ ∫ x in (0 : ℝ)..1, f n x) ∧
      Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, f n x) atTop atTop) ∧
    ∃ f : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (f n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      ∀ n, ∫ x in (0 : ℝ)..1, f n x = (-1) ^ (n + 1) := by
  have hn1 (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 (n : ℕ) : (n : ℝ) + 2 ≠ 0 := by positivity
  have hint : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * bump n x =
      (n : ℝ) + 1 := by
    intro n
    rw [intervalIntegral.integral_const_mul, integral_bump]
    field_simp
  refine ⟨⟨fun n x ↦ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * bump n x,
    fun n ↦ (continuous_const.mul (continuous_bump n)).continuousOn,
    fun x hx ↦ tendsto_coeff_mul_bump (fun n ↦ ?_) hx, ?_, ?_⟩,
    fun n x ↦ (-1) ^ (n + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * bump n x,
    fun n ↦ (continuous_const.mul (continuous_bump n)).continuousOn,
    fun x hx ↦ tendsto_coeff_mul_bump (fun n ↦ ?_) hx, fun n ↦ ?_⟩
  · rw [abs_of_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  · intro m n hmn
    simp only [hint]
    exact_mod_cast Nat.add_lt_add_right hmn 1
  · simp_rw [hint]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  · rw [intervalIntegral.integral_const_mul, integral_bump]
    field_simp

/-- **Uniform convergence does not pass through improper integrals.** There are continuous
functions $f_n:\mathbb R\to\mathbb R$ converging uniformly to $0$ on $\mathbb R$ such that
for every $n$ the improper integral $\int_{-\infty}^{\infty}f_n$ exists and equals $1$: the
integrals $\int_a^b f_n$ tend to $1$ as $a\to-\infty$ and $b\to\infty$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.22, p. 245, https://www.jirka.org/ra/; the exercise asks for functions Riemann integrable on
bounded intervals, and continuous ones are chosen here. -/
theorem exists_tendstoUniformly_zero_improper_integral_one :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ TendstoUniformly f 0 atTop ∧
      ∀ n, Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f n x) (atBot ×ˢ atTop) (𝓝 1) := by
  let c (n : ℕ) : ℝ := (((n : ℝ) + 1) * π)⁻¹
  have hc (n : ℕ) : 0 < c n := by positivity
  refine ⟨fun n x ↦ c n * (1 + (x / ((n : ℝ) + 1)) ^ 2)⁻¹, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · have : ∀ x : ℝ, 1 + (x / ((n : ℝ) + 1)) ^ 2 ≠ 0 := fun x ↦ by positivity
    fun_prop (disch := exact this _)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto c atTop (𝓝 0) := by
      have h := (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const
        pi_pos
      exact h.inv_tendsto_atTop
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
    have hq : (1 + (x / ((n : ℝ) + 1)) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x / ((n : ℝ) + 1))])
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_of_pos (hc n),
      abs_of_pos (by positivity)]
    calc c n * (1 + (x / ((n : ℝ) + 1)) ^ 2)⁻¹ ≤ c n * 1 :=
          mul_le_mul_of_nonneg_left hq (hc n).le
      _ < ε := by rw [mul_one]; exact hn
  · have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hint : Integrable (fun x : ℝ ↦ c n * (1 + (x / ((n : ℝ) + 1)) ^ 2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_div hn1).const_mul _
    have hval : ∫ x : ℝ, c n * (1 + (x / ((n : ℝ) + 1)) ^ 2)⁻¹ = 1 := by
      rw [MeasureTheory.integral_const_mul, Measure.integral_comp_div (fun y : ℝ ↦ (1 + y ^ 2)⁻¹),
        integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (by positivity)]
      simp only [c]
      field_simp
    have h := intervalIntegral_tendsto_integral hint tendsto_fst tendsto_snd
    rwa [hval] at h

end Real

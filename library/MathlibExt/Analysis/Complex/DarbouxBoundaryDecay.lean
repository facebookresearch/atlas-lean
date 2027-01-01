/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.Complex.Wiman
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.DenselyOrdered
import MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable
import MathlibExt.Analysis.Fourier.AddCircle.RiemannLebesgue

/-!
# Darboux's coefficient decay theorem

If $F$ is holomorphic on the open unit disc, continuous on the closed unit disc, and its angular
trace $\theta \mapsto F(e^{i\theta})$ is $C^k$, then the Taylor coefficients of $F$ at $0$ are
$o(n^{-k})$: `darboux_taylor_coefficient_isLittleO`.
-/

namespace WantedExt.Combinatorics.DarbouxBoundaryDecayWanted

open Filter MeasureTheory Topology MathlibExt.Analysis.Fourier.AddCircle
open scoped Asymptotics Real

-- The trace `θ ↦ F (exp (θ i))` has period `2π`.
private theorem trace_periodic (F : ℂ → ℂ) :
    Function.Periodic (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * Complex.I))) (2 * π) := by
  intro θ
  simp only
  rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + 2 * π * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

-- Every iterated derivative of a `c`-periodic function is `c`-periodic.
private theorem periodic_iteratedDeriv {f : ℝ → ℂ} {c : ℝ} (hf : Function.Periodic f c)
    (j : ℕ) : Function.Periodic (iteratedDeriv j f) c := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro x
    have h : (fun y => iteratedDeriv j f (y + c)) = iteratedDeriv j f := funext ih
    rw [← deriv_comp_add_const, h]

-- Cauchy's formula on the circle of radius `R`: when `F` is the sum of its Cauchy power series on
-- the disc of radius `R > 0`, `∫₀^{2π} e^{-inθ} F(R e^{iθ}) dθ = 2π Rⁿ aₙ`.
private theorem integral_exp_mul_eq {F : ℂ → ℂ} {R : NNReal}
    (hps : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 R) 0 R) (hR : 0 < (R : ℝ)) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
        F (((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      2 * π * ((R : ℝ) : ℂ) ^ n * Complex.wimanTaylorCoefficient F n := by
  have hr : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcirc : (∮ z in C(0, (R : ℝ)), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • F z) =
      Complex.I * (((R : ℝ) : ℂ) ^ n)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
          F (((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have he : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    simp only [deriv_circleMap, circleMap_zero, sub_zero, smul_eq_mul, one_div, inv_pow, mul_pow]
    rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul]
    field_simp
  have hfac := hps.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv, cauchyPowerSeries_apply, hcirc] at hfac
  set J := ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
    F (((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.wimanTaylorCoefficient, ← hfac]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp

-- Continuity in the radius: `r ↦ ∫₀^{2π} e^{-inθ} F(r e^{iθ}) dθ` is continuous on `[0, 1]`.
private theorem continuousOn_integral_radius {F : ℂ → ℂ}
    (hclosed : ContinuousOn F (Metric.closedBall 0 1)) (n : ℕ) :
    ContinuousOn (fun r : ℝ => ∫ θ in (0 : ℝ)..2 * π,
      Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
        F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous fun p : Set.Icc (0 : ℝ) 1 × ℝ =>
      ((p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by fun_prop
  have hmem : ∀ p : Set.Icc (0 : ℝ) 1 × ℝ,
      ((p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro p
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    exact p.1.2.2
  have hF : Continuous fun p : Set.Icc (0 : ℝ) 1 × ℝ =>
      F (((p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
    hclosed.comp_continuous hmap hmem
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : Set.Icc (0 : ℝ) 1) (θ : ℝ) => Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
      F (((x : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    ((by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) 1 × ℝ =>
      Complex.exp (-(n : ℂ) * ((p.2 : ℂ) * Complex.I))).mul hF) 0 (2 * π)

-- On the unit circle: `∫₀^{2π} e^{-inθ} F(e^{iθ}) dθ = 2π aₙ`, the limit `r → 1` of the identity on
-- the circles of radius `r < 1`, both sides being continuous in `r` on `[0, 1]`.
private theorem integral_exp_mul_trace {F : ℂ → ℂ}
    (hps : ∀ R : NNReal, 0 < R → (R : ℝ) < 1 →
      HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 R) 0 R)
    (hclosed : ContinuousOn F (Metric.closedBall 0 1)) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
        F (Complex.exp ((θ : ℂ) * Complex.I)) =
      2 * π * Complex.wimanTaylorCoefficient F n := by
  have heq : Set.EqOn (fun r : ℝ => ∫ θ in (0 : ℝ)..2 * π,
      Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
        F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (fun r : ℝ => 2 * π * (r : ℂ) ^ n * Complex.wimanTaylorCoefficient F n) (Set.Ioo 0 1) := by
    intro r hr
    exact integral_exp_mul_eq (R := ⟨r, hr.1.le⟩) (hps ⟨r, hr.1.le⟩ hr.1 hr.2) hr.1 n
  have h1 := heq.of_subset_closure (continuousOn_integral_radius hclosed n)
    (by fun_prop) Set.Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [Complex.ofReal_one, one_mul, one_pow, mul_one] using h1

-- The `n`-th Fourier coefficient of the trace on `[0, 2π]` is the Taylor coefficient `aₙ`.
private theorem fourierCoeffOn_trace {F : ℂ → ℂ}
    (hps : ∀ R : NNReal, 0 < R → (R : ℝ) < 1 →
      HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 R) 0 R)
    (hclosed : ContinuousOn F (Metric.closedBall 0 1)) (n : ℕ) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * Complex.I))) n =
      Complex.wimanTaylorCoefficient F n := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hint : (∫ x in (0 : ℝ)..2 * π, fourier (-(n : ℤ)) (x : AddCircle (2 * π - 0)) •
      F (Complex.exp ((x : ℂ) * Complex.I))) =
      ∫ θ in (0 : ℝ)..2 * π, Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) *
        F (Complex.exp ((θ : ℂ) * Complex.I)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    field_simp
    ring
  rw [fourierCoeffOn_eq_integral, hint, integral_exp_mul_trace hps hclosed n, Complex.real_smul]
  push_cast
  simp only [sub_zero]
  field_simp

-- Integration by parts, `j ≤ k` times: `(i n)^j ĉₙ(g) = ĉₙ(g^{(j)})` for `n ≠ 0`, the boundary
-- terms vanishing by periodicity.
private theorem fourierCoeffOn_iteratedDeriv {g : ℝ → ℂ} {k : ℕ} (hg : ContDiff ℝ k g)
    (hper : Function.Periodic g (2 * π)) {n : ℤ} (hn : n ≠ 0) :
    ∀ j ≤ k, (Complex.I * n) ^ j * fourierCoeffOn Real.two_pi_pos g n =
      fourierCoeffOn Real.two_pi_pos (iteratedDeriv j g) n := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j < k := Nat.lt_of_succ_le hj
    have hdiff : Differentiable ℝ (iteratedDeriv j g) :=
      hg.differentiable_iteratedDeriv j (by exact_mod_cast hj')
    have hcont : Continuous (iteratedDeriv (j + 1) g) :=
      hg.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)
    have hibp := C1FourierSummable.fourierCoeffOn_eq_of_hasDerivAt
      Real.two_pi_pos (periodic_iteratedDeriv hper j)
      (fun x => by rw [iteratedDeriv_succ]; exact (hdiff x).hasDerivAt)
      (hcont.intervalIntegrable 0 (2 * π)) hn
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [pow_succ', mul_assoc, ih hj'.le, hibp]
    push_cast
    field_simp

/-- **Darboux's coefficient decay theorem.** Let `F` be holomorphic on the open unit disc and
continuous on the closed unit disc. For a natural number `k`, suppose the angular trace
`θ ↦ F (exp (θ i))` on `ℝ` is `C^k`. This is a real differentiability condition on the trace,
not complex differentiability on or across the boundary. If `a_n` is the ordinary Taylor
coefficient at zero (`Complex.wimanTaylorCoefficient F n`), then `a_n = o(1/n^k)` as
`n → ∞`. The sequence is indexed by `n + 1` to use only positive indices. For `k = 0`, the
comparison sequence is constant one, so the coefficients tend to zero.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §VI.11, p. 436, Theorem VI.14, Eq. (77), and its proof following
Eq. (78), <https://ac.cs.princeton.edu/home/AC.pdf>. -/
public theorem darboux_taylor_coefficient_isLittleO (F : ℂ → ℂ) (k : ℕ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hclosed : ContinuousOn F (Metric.closedBall 0 1))
    (htrace : ContDiff ℝ k (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * Complex.I)))) :
    (fun n : ℕ => Complex.wimanTaylorCoefficient F (n + 1))
      =o[atTop] (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ k)⁻¹) := by
  -- On each closed disc of radius `r < 1`, `F` is the sum of its Cauchy power series.
  have hps : ∀ R : NNReal, 0 < R → (R : ℝ) < 1 →
      HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 R) 0 R := fun R hR0 hR1 =>
    DifferentiableOn.hasFPowerSeriesOnBall (hF.mono (Metric.closedBall_subset_ball hR1)) hR0
  set g : ℝ → ℂ := fun θ => F (Complex.exp ((θ : ℂ) * Complex.I)) with hg
  have hper : Function.Periodic g (2 * π) := trace_periodic F
  -- The Fourier coefficients of the `k`-th derivative of the trace tend to zero: Riemann–Lebesgue
  -- for its continuous lift to the circle.
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hRL : Tendsto (fun n : ℤ => fourierCoeffOn Real.two_pi_pos (iteratedDeriv k g) n) cofinite
      (𝓝 0) := by
    have h := RiemannLebesgue.tendsto_fourierCoeff_cofinite_of_continuous
      (g := C1FourierSummable.liftPeriodicContinuousMap (periodic_iteratedDeriv hper k)
        (htrace.continuous_iteratedDeriv k le_rfl))
    simpa only [C1FourierSummable.fourierCoeff_liftPeriodicContinuousMap Real.two_pi_pos] using h
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Nat.cast_injective.comp (add_left_injective 1)).tendsto_cofinite
  have hlim := hRL.comp hnat
  -- `(i (n + 1))^k aₙ₊₁` is the `(n + 1)`-th Fourier coefficient of the `k`-th derivative.
  have hkey : ∀ n : ℕ, (Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ)) ^ k *
      Complex.wimanTaylorCoefficient F (n + 1) =
      fourierCoeffOn Real.two_pi_pos (iteratedDeriv k g) ((n + 1 : ℕ) : ℤ) := by
    intro n
    rw [← fourierCoeffOn_trace hps hclosed (n + 1)]
    exact fourierCoeffOn_iteratedDeriv htrace hper (by omega) k le_rfl
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hlim.eventually (Metric.closedBall_mem_nhds 0 hε)] with n hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ k := by positivity
  have hnorm : ‖(Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ)) ^ k‖ = ((n + 1 : ℕ) : ℝ) ^ k := by
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Int.cast_natCast, Complex.norm_natCast]
  have h1 : ((n + 1 : ℕ) : ℝ) ^ k * ‖Complex.wimanTaylorCoefficient F (n + 1)‖ ≤ ε := by
    rw [← hnorm, ← norm_mul, hkey n]
    simpa only [Function.comp_apply, Metric.mem_closedBall, dist_zero_right] using hn
  rw [norm_inv, norm_pow, Real.norm_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

end WantedExt.Combinatorics.DarbouxBoundaryDecayWanted

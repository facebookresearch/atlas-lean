/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Averages of a periodic function along an irrational rotation

For a continuous $2\pi$-periodic $f:\mathbb R\to\mathbb R$, the averages
$\frac1n\sum_{j=1}^nf(j\gamma)$ tend to $\frac1{2\pi}\int_0^{2\pi}f$ when $\gamma/(2\pi)$ is
irrational. The case of a trigonometric monomial $e^{ikx}$ is treated first; the general case
follows by uniform approximation by trigonometric polynomials.

The hypothesis is on $\gamma/(2\pi)$ and not on $\gamma$: for $\gamma=2\pi$, which is irrational
(by `irrational_pi` and `Irrational.natCast_mul`), and $f=\cos$, every average of at least one
term equals $1$ (by `Real.cos_int_mul_two_pi`) while the mean of $\cos$ is $0$ (by
`integral_cos`, `Real.sin_two_pi` and `Real.sin_zero`).
-/

public section

open Complex Filter Topology Finset MeasureTheory

namespace IrrationalRotationAverages

/-- Averages of `φ` along the orbit `γ, 2γ, …, nγ`. -/
private noncomputable def avg (γ : ℝ) (φ : ℝ → ℂ) (n : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j ∈ range n, φ ((j + 1 : ℕ) * γ)

/-- Mean of `φ` over one period. -/
private noncomputable def mean (φ : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, φ x

private theorem avg_add (γ : ℝ) (φ ψ : ℝ → ℂ) (n : ℕ) :
    avg γ (fun x ↦ φ x + ψ x) n = avg γ φ n + avg γ ψ n := by
  simp only [avg, sum_add_distrib, mul_add]

private theorem avg_smul (γ : ℝ) (c : ℂ) (φ : ℝ → ℂ) (n : ℕ) :
    avg γ (fun x ↦ c * φ x) n = c * avg γ φ n := by
  simp only [avg, ← mul_sum]; ring

private theorem mean_add {φ ψ : ℝ → ℂ} (hφ : IntervalIntegrable φ volume 0 (2 * Real.pi))
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) :
    mean (fun x ↦ φ x + ψ x) = mean φ + mean ψ := by
  simp only [mean]
  rw [intervalIntegral.integral_add hφ hψ,
    mul_add]

private theorem mean_smul (c : ℂ) (φ : ℝ → ℂ) : mean (fun x ↦ c * φ x) = c * mean φ := by
  simp only [mean, intervalIntegral.integral_const_mul]; ring

/-- Averages of a geometric progression with ratio `z ≠ 1`, `‖z‖ ≤ 1`, tend to zero. -/
private theorem tendsto_avg_geom {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * ∑ j ∈ range n, z ^ (j + 1)) atTop (𝓝 0) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hbound : ∀ n : ℕ, ‖∑ j ∈ range n, z ^ (j + 1)‖ ≤ 2 / ‖z - 1‖ := fun n ↦ by
    have hsum : ∑ j ∈ range n, z ^ (j + 1) = z * ((z ^ n - 1) / (z - 1)) := by
      simp only [pow_succ', ← mul_sum, geom_sum_eq h1]
    rw [hsum, norm_mul, norm_div]
    have h2 : ‖z ^ n - 1‖ ≤ 2 := calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_pow, norm_one]
        linarith [pow_le_one₀ (n := n) (norm_nonneg z) hz]
    calc ‖z‖ * (‖z ^ n - 1‖ / ‖z - 1‖) ≤ 1 * (2 / ‖z - 1‖) := by gcongr
      _ = 2 / ‖z - 1‖ := one_mul _
  refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))
  rw [norm_mul, norm_inv, norm_natCast, inv_mul_eq_div]
  gcongr
  exact hbound n

/-- The theorem for a single exponential `x ↦ e^{ikx}`. -/
private theorem tendsto_avg_exp {γ : ℝ} (hγ : Irrational (γ / (2 * Real.pi))) (k : ℤ) :
    Tendsto (avg γ fun x ↦ exp (k * x * I)) atTop (𝓝 (mean fun x ↦ exp (k * x * I))) := by
  have hπ := Real.pi_pos
  rcases eq_or_ne k 0 with rfl | hk
  · have hmean : (mean fun x ↦ exp ((0 : ℤ) * x * I)) = 1 := by
      simp only [mean, Int.cast_zero, zero_mul, exp_zero, intervalIntegral.integral_const,
        sub_zero, real_smul, mul_one]
      push_cast
      field_simp
    rw [hmean]
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    simp only [avg, Int.cast_zero, zero_mul, exp_zero, sum_const, card_range, nsmul_eq_mul,
      mul_one]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)]
  · set z := exp (k * γ * I) with hzdef
    have hz : ‖z‖ = 1 := by
      rw [hzdef, show (k : ℂ) * γ * I = ((k * γ : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
    have h1 : z ≠ 1 := by
      intro h
      obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h
      have hre : (k : ℝ) * γ = m * (2 * Real.pi) := by
        have := congrArg (fun w ↦ (w / I).re) hm
        simp only [mul_div_assoc, div_self I_ne_zero] at this
        simpa [mul_div_assoc, I_ne_zero] using this
      apply hγ
      refine ⟨(m : ℚ) / k, ?_⟩
      push_cast
      field_simp
      linarith
    have hmean : (mean fun x ↦ exp (k * x * I)) = 0 := by
      have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
      simp only [mean]
      have : (∫ x in (0 : ℝ)..2 * Real.pi, exp (k * x * I)) = 0 := by
        rw [show (fun x : ℝ ↦ exp (k * x * I)) = fun x : ℝ ↦ exp ((k * I) * x) by
          funext x; ring_nf, integral_exp_mul_complex hc]
        rw [show (k : ℂ) * I * ↑(2 * Real.pi) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
          exp_int_mul_two_pi_mul_I]
        simp
      rw [this, mul_zero]
    rw [hmean]
    refine (tendsto_avg_geom hz.le h1).congr fun n ↦ ?_
    simp only [avg]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hzdef, ← exp_nat_mul]
    congr 1
    push_cast; ring

/-- The theorem for complex trigonometric polynomials, i.e. the span of the Fourier monomials. -/
private theorem tendsto_avg_span {γ : ℝ} (hγ : Irrational (γ / (2 * Real.pi)))
    {P : C(AddCircle (2 * Real.pi), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) :
    Tendsto (avg γ fun x ↦ P x) atTop (𝓝 (mean fun x ↦ P x)) := by
  have hc : ∀ Q : C(AddCircle (2 * Real.pi), ℂ), Continuous fun x : ℝ ↦ Q x :=
    fun Q ↦ Q.continuous.comp (AddCircle.continuous_mk' _)
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    have he : (fun x : ℝ ↦ fourier (T := 2 * Real.pi) k x) = fun x : ℝ ↦ exp (k * x * I) := by
      funext x
      rw [fourier_coe_apply]
      congr 1
      field_simp
      push_cast
      ring
    rw [he]
    exact tendsto_avg_exp hγ k
  | zero =>
    have h0 : (fun x : ℝ ↦ (0 : C(AddCircle (2 * Real.pi), ℂ)) x) = fun _ ↦ (0 : ℂ) := by
      funext x; simp
    have h1 : avg γ (fun _ ↦ (0 : ℂ)) = fun _ ↦ 0 := by funext n; simp [avg]
    rw [h0, h1]
    simp [mean]
  | add P Q _ _ hP hQ =>
    simp only [ContinuousMap.add_apply]
    rw [mean_add ((hc P).intervalIntegrable _ _) ((hc Q).intervalIntegrable _ _)]
    exact (hP.add hQ).congr fun n ↦ (avg_add γ _ _ n).symm
  | smul c P _ hP =>
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [mean_smul]
    exact (hP.const_mul c).congr fun n ↦ (avg_smul γ c _ n).symm

/-- **Averages of a periodic function along an irrational rotation.** Let $f:\mathbb R\to\mathbb R$
be continuous with $f(x+2\pi)=f(x)$ for all real $x$, and let $\gamma/(2\pi)$ be irrational. Then
$\frac1n\sum_{j=1}^nf(j\gamma)\to\frac1{2\pi}\int_0^{2\pi}f$.

Source: proved here; irrationality of $\gamma$ alone is not enough (see
`exists_irrational_not_tendsto`). See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0,
Exercise 19.9, p. 215, hint pp. 452–453 (not read; unverified). -/
theorem tendsto_average_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) {γ : ℝ} (hγ : Irrational (γ / (2 * Real.pi))) :
    Tendsto (fun n : ℕ ↦ (1 / n : ℝ) * ∑ j ∈ Icc 1 n, f (j * γ)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, f x)) := by
  have hπ := Real.pi_pos
  set F : ℝ → ℂ := fun x ↦ (f x : ℂ) with hFdef
  have hFc : Continuous F := continuous_ofReal.comp hf
  have hFper : Function.Periodic F (2 * Real.pi) := fun x ↦ by simp [hFdef, hper x]
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hFper.lift, continuous_coinduced_dom.mpr hFc⟩
  have hG : ∀ x : ℝ, G x = F x := fun x ↦ hFper.lift_coe x
  have hc : ∀ Q : C(AddCircle (2 * Real.pi), ℂ), Continuous fun x : ℝ ↦ Q x :=
    fun Q ↦ Q.continuous.comp (AddCircle.continuous_mk' _)
  -- the complex statement, by an `ε / 3` argument
  have hmain : Tendsto (avg γ F) atTop (𝓝 (mean F)) := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem :
        G ∈ (Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]; trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
    obtain ⟨P, hPspan, hGP⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
    have hpt : ∀ x : ℝ, ‖F x - P x‖ ≤ ε / 3 := fun x ↦ by
      rw [← hG x, ← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist _).trans hGP.le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_avg_span hγ hPspan) (ε / 3)
      (by positivity)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have havg : ‖avg γ F n - avg γ (fun x ↦ P x) n‖ ≤ ε / 3 := by
      simp only [avg, ← mul_sub, ← sum_sub_distrib]
      rw [norm_mul, norm_inv, norm_natCast]
      rw [inv_mul_le_iff₀ (by linarith)]
      calc ‖∑ j ∈ range n, (F (((j + 1 : ℕ) : ℝ) * γ) - P (((j + 1 : ℕ) : ℝ) * γ))‖
          ≤ ∑ j ∈ range n, ‖F (((j + 1 : ℕ) : ℝ) * γ) - P (((j + 1 : ℕ) : ℝ) * γ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ range n, ε / 3 := sum_le_sum fun j _ ↦ hpt _
        _ = n * (ε / 3) := by rw [sum_const, card_range, nsmul_eq_mul]
    have hmean : ‖mean F - mean fun x ↦ P x‖ ≤ ε / 3 := by
      simp only [mean, ← mul_sub]
      rw [← intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
        ((hc P).intervalIntegrable _ _), norm_mul]
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (f := fun x ↦ F x - P x) (C := ε / 3) fun x _ ↦ hpt x
      rw [sub_zero, abs_of_pos (by positivity)] at hI
      rw [show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
        rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_of_nonneg (by positivity)]]
      calc 1 / (2 * Real.pi) * ‖∫ x in (0 : ℝ)..2 * Real.pi, (F x - P x)‖
          ≤ 1 / (2 * Real.pi) * (ε / 3 * (2 * Real.pi)) := by gcongr
        _ = ε / 3 := by field_simp
    have hP := hN n ((le_max_left _ _).trans hn)
    rw [dist_eq_norm] at hP ⊢
    calc ‖avg γ F n - mean F‖ = ‖(avg γ F n - avg γ (fun x ↦ P x) n) +
          (avg γ (fun x ↦ P x) n - mean fun x ↦ P x) + ((mean fun x ↦ P x) - mean F)‖ := by
          congr 1; ring
      _ ≤ ‖avg γ F n - avg γ (fun x ↦ P x) n‖ + ‖avg γ (fun x ↦ P x) n - mean fun x ↦ P x‖ +
          ‖(mean fun x ↦ P x) - mean F‖ := norm_add₃_le
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (mean fun x ↦ P x)]; linarith
      _ = ε := by ring
  -- back to the real statement
  have hre := (continuous_re.tendsto _).comp hmain
  refine hre.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) |>.trans ?_
  · simp only [Function.comp_apply, avg, hFdef]
    rw [show (n : ℂ)⁻¹ * ∑ j ∈ range n, ((f (((j + 1 : ℕ) : ℝ) * γ) : ℝ) : ℂ) =
      (((n : ℝ)⁻¹ * ∑ j ∈ range n, f (((j + 1 : ℕ) : ℝ) * γ) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_re, one_div]
    congr 1
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun j _ ↦ ?_
    congr 2
    push_cast; ring
  · simp only [mean, hFdef]
    rw [intervalIntegral.integral_ofReal,
      show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_mul, ofReal_re]

/-- **Irrationality of $\gamma$ alone is not enough.** There is an irrational $\gamma$ (the proof
takes $\gamma=2\pi$) such that, for the continuous $2\pi$-periodic function $\cos$ (by
`Real.continuous_cos` and `Real.cos_periodic`), the averages
$\frac1n\sum_{j=1}^n\cos(j\gamma)$ do not tend to $\frac1{2\pi}\int_0^{2\pi}\cos$.

Source: proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Exercise
19.9, p. 215 (not read; unverified). -/
theorem exists_irrational_not_tendsto :
    ∃ γ : ℝ, Irrational γ ∧
      ¬ Tendsto (fun n : ℕ ↦ (1 / n : ℝ) * ∑ j ∈ Icc 1 n, Real.cos (j * γ)) atTop
        (𝓝 ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x)) := by
  refine ⟨2 * Real.pi, by simpa using irrational_pi.natCast_mul (m := 2) two_ne_zero, ?_⟩
  intro h
  have h1 : Tendsto (fun n : ℕ ↦ (1 / n : ℝ) * ∑ j ∈ Icc 1 n, Real.cos (j * (2 * Real.pi)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have : ∀ j ∈ Icc 1 n, Real.cos (j * (2 * Real.pi)) = 1 := fun j _ ↦ by
      rw [show (j : ℝ) * (2 * Real.pi) = (j : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi]
    dsimp only
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      one_div, inv_mul_cancel₀ (by positivity)]
  have h0 : (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero, mul_zero]
  rw [h0] at h
  exact one_ne_zero (tendsto_nhds_unique h1 h)

end IrrationalRotationAverages

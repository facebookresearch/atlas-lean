/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Weight
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.WeightedExpSumAux
import MathlibExt.Analysis.SpecialFunctions.VanDerCorputDerivativeTests
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The smoothly weighted exponential sum $\sum_n w(n/X) n^{i\tau}$

For reals $X \ge 1$ and $|\tau| \ge 1$ and every $j \ge 0$,
$$\Bigl|\sum_n w(n/X)\, n^{i\tau}\Bigr| \ll_j |\tau|^{1/2} + X |\tau|^{-j},$$
where $w$ is the smooth weight on $[1, 2]$. This is the exponential sum bound that closes the
proof given here of the Montgomery–Halász–Huxley estimate, which
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1, (1.1))][guth2024largevalues] use; that estimate is therefore proved here as well.

Let $F_\tau(u) = w(u) u^{i\tau}$. Poisson summation gives
$\sum_n w(n/X) n^{i\tau} = X^{1 + i\tau} \sum_{m \in \mathbb{Z}} \hat F_\tau(mX)$, and
$\hat F_\tau(\xi) = \int_{1/2}^{3} w(u)\, e^{i\varphi(u)}\, du$ with
$\varphi(u) = \tau \log u - 2\pi \xi u$. The terms are bounded as follows.

* $m = 0$: integrating by parts $j$ times against $e^{i\tau \log u}$ gives
  $\hat F_\tau(0) \ll_j |\tau|^{-j}$.
* $|mX| \ge 4|\tau|$: then $|\varphi'| \ge 4|\xi|$ while $|\varphi''|, |\varphi'''| \le 4|\xi|$ on
  $[1/2, 3]$, and two integrations by parts give $\hat F_\tau(mX) \ll (mX)^{-2}$; these terms
  contribute $O(1/X)$ in total.
* $0 < |m| X < 4|\tau|$: van der Corput's second derivative test, with
  $|\varphi''(u)| = |\tau|/u^2 \ge |\tau|/9$, gives $\hat F_\tau(mX) \ll |\tau|^{-1/2}$; there
  are at most $8|\tau|/X$ such $m$, so they contribute $O(|\tau|^{1/2})$ in total.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped ContDiff FourierTransform Real

/-! ### The amplitude $w(u) u^{i\tau}$ and its Fourier transform -/

-- The function `u ↦ w(u) u^{iτ}`, with `u^{iτ}` written through the real logarithm.
private noncomputable def wFun (τ u : ℝ) : ℂ := (weight u : ℂ) * cexp ((τ * Real.log u : ℝ) * I)

private theorem wFun_eq_zero (τ : ℝ) {u : ℝ} (hu : u ∉ Icc (1 : ℝ) 2) : wFun τ u = 0 := by
  simp [wFun, weight_eq_zero_of_notMem hu]

private theorem continuous_wFun (τ : ℝ) : Continuous (wFun τ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x 1 with hx | hx
  · have h : wFun τ =ᶠ[𝓝 x] fun _ => 0 :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx) fun y hy =>
        wFun_eq_zero τ fun h => by
          have := h.1
          simp only [mem_Iio] at hy
          linarith
    exact continuousAt_const.congr h.symm
  · have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    have hw : Continuous fun u => (weight u : ℂ) :=
      continuous_ofReal.comp contDiff_weight.continuous
    have hl : ContinuousAt (fun u => ((τ * Real.log u : ℝ) : ℂ)) x :=
      continuous_ofReal.continuousAt.comp (f := fun u => τ * Real.log u)
        (continuousAt_const.mul (Real.continuousAt_log hx0))
    exact hw.continuousAt.mul (hl.mul continuousAt_const).cexp

private theorem fourier_wFun_eq (τ ξ : ℝ) :
    𝓕 (wFun τ) ξ = ∫ u in (1 / 2 : ℝ)..3,
      (weight u : ℂ) * cexp ((τ * Real.log u - 2 * π * ξ * u : ℝ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ u : ℝ, cexp (↑(-2 * π * u * ξ) * I) • wFun τ u =
      (weight u : ℂ) * cexp ((τ * Real.log u - 2 * π * ξ * u : ℝ) * I) := by
    intro u
    rw [smul_eq_mul, wFun, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  rw [weight_eq_zero_of_notMem fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩]
  simp

/-! ### Derivatives of the weight -/

private theorem hasDerivAt_weight (x : ℝ) : HasDerivAt weight (deriv weight x) x :=
  (contDiff_weight.differentiable (by simp) x).hasDerivAt

private theorem contDiff_deriv_weight : ContDiff ℝ ∞ (deriv weight) := by
  simpa using contDiff_weight.iterate_deriv 1

private theorem hasDerivAt_deriv_weight (x : ℝ) :
    HasDerivAt (deriv weight) (deriv (deriv weight) x) x :=
  (contDiff_deriv_weight.differentiable (by simp) x).hasDerivAt

private theorem continuous_deriv_deriv_weight : Continuous (deriv (deriv weight)) := by
  simpa using (contDiff_deriv_weight.iterate_deriv 1).continuous

private theorem exists_weight_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ x, |weight x| ≤ M ∧ |deriv weight x| ≤ M ∧ |deriv (deriv weight) x| ≤ M := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_iteratedDeriv_weight 1
  obtain ⟨C₂, hC₂⟩ := exists_bound_iteratedDeriv_weight 2
  refine ⟨1 + |C₁| + |C₂|, by positivity, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [abs_of_nonneg (weight_nonneg x)]
    linarith [weight_le_one x, abs_nonneg C₁, abs_nonneg C₂]
  · have := hC₁ x
    rw [iteratedDeriv_one] at this
    linarith [le_abs_self C₁, abs_nonneg C₂]
  · have := hC₂ x
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    linarith [le_abs_self C₂, abs_nonneg C₁]

private theorem weight_vanish (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 2) : weight x = 0 :=
  weight_eq_zero_of_notMem hx

private theorem half_notMem : (1 / 2 : ℝ) ∉ Icc (1 : ℝ) 2 := by norm_num [mem_Icc]

private theorem three_notMem : (3 : ℝ) ∉ Icc (1 : ℝ) 2 := by norm_num [mem_Icc]

/-! ### The phase $\tau \log u - 2\pi \xi u$ on $[1/2, 3]$ -/

private theorem pos_of_mem {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 3) : 0 < x := by
  linarith [hx.1]

private theorem inv_le_two_of_mem {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 3) : x⁻¹ ≤ 2 := by
  rw [← one_div, div_le_iff₀ (pos_of_mem hx)]
  linarith [hx.1]

private theorem hasDerivAt_phase (τ ξ : ℝ) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 3) :
    HasDerivAt (fun x => τ * Real.log x - 2 * π * ξ * x) (τ * x⁻¹ - 2 * π * ξ) x := by
  have := ((Real.hasDerivAt_log (pos_of_mem hx).ne').const_mul τ).sub
    ((hasDerivAt_id x).const_mul (2 * π * ξ))
  exact this.congr_deriv (by ring)

private theorem hasDerivAt_phase₁ (τ ξ : ℝ) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 3) :
    HasDerivAt (fun x => τ * x⁻¹ - 2 * π * ξ) (-τ * x⁻¹ ^ 2) x := by
  have := ((hasDerivAt_inv (pos_of_mem hx).ne').const_mul τ).sub_const (2 * π * ξ)
  exact this.congr_deriv (by rw [inv_pow]; ring)

private theorem hasDerivAt_phase₂ (τ : ℝ) {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 3) :
    HasDerivAt (fun x => -τ * x⁻¹ ^ 2) (2 * τ * x⁻¹ ^ 3) x := by
  have := ((hasDerivAt_inv (pos_of_mem hx).ne').pow 2).const_mul (-τ)
  exact this.congr_deriv (by push_cast; ring)

/-! ### Bounds for the Fourier transform -/

-- Large frequencies: two integrations by parts.
private theorem exists_norm_fourier_wFun_le_tail : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ξ : ℝ, ξ ≠ 0 → 4 * |τ| ≤ |ξ| → ‖𝓕 (wFun τ) ξ‖ ≤ B / ξ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_weight_bound
  refine ⟨5 / 4 * M, by positivity, fun τ ξ hξ hτξ => ?_⟩
  have hξ' : 0 < |ξ| := abs_pos.mpr hξ
  have hπ := Real.pi_gt_three
  have hlow : ∀ x ∈ Icc (1 / 2 : ℝ) 3, 4 * |ξ| ≤ |τ * x⁻¹ - 2 * π * ξ| := by
    intro x hx
    have h2 := inv_le_two_of_mem hx
    have h0 : 0 ≤ x⁻¹ := inv_nonneg.mpr (pos_of_mem hx).le
    have h1 : |τ * x⁻¹| ≤ 2 * |τ| := by
      rw [abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg τ]
    have h3 : |2 * π * ξ| = 2 * π * |ξ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h4 := abs_sub_abs_le_abs_sub (2 * π * ξ) (τ * x⁻¹)
    rw [abs_sub_comm] at h4
    nlinarith [mul_le_mul_of_nonneg_right hπ.le hξ'.le]
  have hφ₂b : ∀ x ∈ Icc (1 / 2 : ℝ) 3, |-τ * x⁻¹ ^ 2| ≤ 4 * |ξ| := by
    intro x hx
    have h0 : 0 ≤ x⁻¹ := inv_nonneg.mpr (pos_of_mem hx).le
    have h2 : x⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 (inv_le_two_of_mem hx) 2
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ x⁻¹ ^ 2)]
    nlinarith [abs_nonneg τ]
  have hφ₃b : ∀ x ∈ Icc (1 / 2 : ℝ) 3, |2 * τ * x⁻¹ ^ 3| ≤ 4 * |ξ| := by
    intro x hx
    have h0 : 0 ≤ x⁻¹ := inv_nonneg.mpr (pos_of_mem hx).le
    have h2 : x⁻¹ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 (inv_le_two_of_mem hx) 3
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ x⁻¹ ^ 3)]
    nlinarith [abs_nonneg τ]
  have hφ₃c : ContinuousOn (fun x : ℝ => 2 * τ * x⁻¹ ^ 3) (Icc (1 / 2 : ℝ) 3) :=
    continuousOn_const.mul ((continuousOn_inv₀.mono fun x hx => (pos_of_mem hx).ne').pow 3)
  have h := norm_integral_mul_exp_le_of_two_ibp (α := 1 / 2) (β := 3) (L := 4 * |ξ|) (M := M)
    (by norm_num) (by positivity) (fun x _ => hasDerivAt_weight x)
    (fun x _ => hasDerivAt_deriv_weight x) continuous_deriv_deriv_weight.continuousOn
    (fun x hx => hasDerivAt_phase τ ξ hx) (fun x hx => hasDerivAt_phase₁ τ ξ hx)
    (fun x hx => hasDerivAt_phase₂ τ hx) hφ₃c
    (weight_vanish _ half_notMem) (weight_vanish _ three_notMem)
    (deriv_eq_zero_of_forall_notMem weight_vanish half_notMem)
    (deriv_eq_zero_of_forall_notMem weight_vanish three_notMem)
    (fun x _ => hM x) hlow hφ₂b hφ₃b
  rw [fourier_wFun_eq]
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, sq_abs]
  field_simp
  ring

-- All frequencies: the second derivative test.
private theorem exists_norm_fourier_wFun_le_sqrt : ∃ A : ℝ, 0 ≤ A ∧
    ∀ τ ξ : ℝ, τ ≠ 0 → ‖𝓕 (wFun τ) ξ‖ ≤ A / Real.sqrt |τ| := by
  obtain ⟨M, hM0, hM⟩ := exists_weight_bound
  refine ⟨45 * M, by positivity, fun τ ξ hτ => ?_⟩
  have hτ' : 0 < |τ| := abs_pos.mpr hτ
  have hlow : ∀ x ∈ Icc (1 / 2 : ℝ) 3, |τ| / 9 ≤ |-τ * x⁻¹ ^ 2| := by
    intro x hx
    have hx0 := pos_of_mem hx
    have h9 : 1 / 9 ≤ x⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hx.2])
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ x⁻¹ ^ 2)]
    nlinarith
  have hφ₂c : ContinuousOn (fun x : ℝ => -τ * x⁻¹ ^ 2) (Icc (1 / 2 : ℝ) 3) :=
    continuousOn_const.mul ((continuousOn_inv₀.mono fun x hx => (pos_of_mem hx).ne').pow 2)
  have h := MathlibExt.Analysis.VanDerCorputDerivativeTests.norm_integral_mul_exp_le_of_second_deriv
    (a := 1 / 2) (b := 3) (r := |τ| / 9) (by norm_num) (by positivity)
    (fun x hx => hasDerivAt_phase τ ξ hx) (fun x hx => hasDerivAt_phase₁ τ ξ hx) hφ₂c hlow
    (g := fun x => (weight x : ℂ)) (g' := fun x => ((deriv weight x : ℝ) : ℂ))
    (fun x _ => (hasDerivAt_weight x).ofReal_comp)
    (continuous_ofReal.comp contDiff_deriv_weight.continuous).continuousOn
  have hint : ∫ x in (1 / 2 : ℝ)..3, ‖((deriv weight x : ℝ) : ℂ)‖ ≤ 5 / 2 * M := by
    have hc : Continuous fun x => ‖((deriv weight x : ℝ) : ℂ)‖ :=
      (continuous_ofReal.comp contDiff_deriv_weight.continuous).norm
    calc ∫ x in (1 / 2 : ℝ)..3, ‖((deriv weight x : ℝ) : ℂ)‖ ≤ ∫ _ in (1 / 2 : ℝ)..3, M :=
          intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => by
              rw [norm_real, Real.norm_eq_abs]
              exact (hM x).2.1
      _ = 5 / 2 * M := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          norm_num
  have hsq : Real.sqrt (|τ| / 9) = Real.sqrt |τ| / 3 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 9),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : 0 < Real.sqrt |τ| := Real.sqrt_pos.mpr hτ'
  rw [fourier_wFun_eq]
  refine h.trans ?_
  rw [weight_vanish _ three_notMem, ofReal_zero, norm_zero, zero_add, hsq]
  calc 6 / (Real.sqrt |τ| / 3) * ∫ x in (1 / 2 : ℝ)..3, ‖((deriv weight x : ℝ) : ℂ)‖
      ≤ 6 / (Real.sqrt |τ| / 3) * (5 / 2 * M) := by gcongr
    _ = 45 * M / Real.sqrt |τ| := by
        field_simp
        ring

-- The zero frequency: decay in the parameter.
private theorem exists_norm_fourier_wFun_zero_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ : ℝ, τ ≠ 0 → ‖𝓕 (wFun τ) 0‖ ≤ C * (|τ| ^ j)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_integral_mul_exp_log_le j weight contDiff_weight weight_vanish
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (by positivity)).trans (hC 1 one_ne_zero)
  refine ⟨C, hC0, fun τ hτ => ?_⟩
  have h := hC τ hτ
  rw [fourier_wFun_eq]
  simp only [mul_zero, zero_mul, sub_zero]
  rw [le_mul_inv_iff₀ (pow_pos (abs_pos.mpr hτ) j)]
  exact h

/-! ### Poisson summation -/

private theorem fourier_wFun_comp_div {X : ℝ} (hX : 0 < X) (τ ξ : ℝ) :
    𝓕 (fun u => wFun τ (u / X)) ξ = X * 𝓕 (wFun τ) (ξ * X) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have : (fun u : ℝ => 𝐞 (-(u * ξ)) • wFun τ (u / X)) =
      fun u => (fun v => 𝐞 (-(v * (ξ * X))) • wFun τ v) (u / X) := by
    funext u
    dsimp only
    rw [show u / X * (ξ * X) = u * ξ by field_simp]
  rw [this, Measure.integral_comp_div (fun v => 𝐞 (-(v * (ξ * X))) • wFun τ v) X,
    abs_of_pos hX, Complex.real_smul]

private theorem wFun_comp_div_eq_zero {X : ℝ} (hX : 0 < X) (τ : ℝ) {u : ℝ}
    (hu : u ∉ Icc X (2 * X)) : wFun τ (u / X) = 0 := by
  refine wFun_eq_zero τ fun h => hu ⟨?_, ?_⟩
  · have := h.1
    rwa [le_div_iff₀ hX, one_mul] at this
  · have := h.2
    rwa [div_le_iff₀ hX] at this

private theorem tsum_wFun_comp_div {X : ℝ} (hX : 0 < X) (τ : ℝ) :
    ∑' n : ℤ, wFun τ ((n : ℝ) / X) = ∑' m : ℤ, (X : ℂ) * 𝓕 (wFun τ) (m * X) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_fourier_wFun_le_tail
  have hc : Continuous fun u : ℝ => wFun τ (u / X) :=
    (continuous_wFun τ).comp (continuous_id.div_const X)
  have hf : (fun u : ℝ => wFun τ (u / X)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [(isCompact_Icc (a := X) (b := 2 * X)).compl_mem_cocompact] with u hu
    rw [wFun_comp_div_eq_zero hX τ hu, norm_zero, zero_mul]
  have hFf : (𝓕 fun u : ℝ => wFun τ (u / X)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound (B / X) ?_
    set R := 4 * |τ| / X + 1 with hR
    filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with x hx
    have hRx : R < |x| := by
      by_contra h
      exact hx (abs_le.mp (not_lt.mp h))
    have hR0 : 0 < R := by positivity
    have hx0 : x ≠ 0 := fun h => by
      rw [h, abs_zero] at hRx
      linarith
    have hxX : x * X ≠ 0 := mul_ne_zero hx0 hX.ne'
    have h4 : 4 * |τ| ≤ |x * X| := by
      rw [abs_mul, abs_of_pos hX]
      have : 4 * |τ| / X ≤ |x| := by linarith
      rwa [div_le_iff₀ hX] at this
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.rpow_neg (abs_nonneg x),
      Real.rpow_two, fourier_wFun_comp_div hX, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hX.le]
    calc X * ‖𝓕 (wFun τ) (x * X)‖ ≤ X * (B / (x * X) ^ 2) := by
          gcongr
          exact hB τ _ hxX h4
      _ = B / X * (|x| ^ 2)⁻¹ := by
          rw [sq_abs]
          field_simp
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hc one_lt_two hf hFf 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hP
  rw [hP]
  simp_rw [fourier_wFun_comp_div hX]

private theorem weightedExpSum_eq {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    weightedExpSum X τ =
      cexp ((τ * Real.log X : ℝ) * I) * ∑' n : ℤ, wFun τ ((n : ℝ) / X) := by
  have hX0 : 0 < X := by linarith
  rw [tsum_eq_sum (s := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).map Nat.castEmbedding), Finset.sum_map,
    Finset.mul_sum]
  · unfold weightedExpSum
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n :=
      (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hX0).ne').trans (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    simp only [Nat.castEmbedding_apply, Int.cast_natCast, wFun]
    rw [cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'), ← Complex.ofReal_natCast,
      ← ofReal_log hn0.le, Real.log_div hn0.ne' hX0.ne']
    have e : cexp (↑(Real.log n) * (I * ↑τ)) = cexp (↑(τ * Real.log X) * I) *
        cexp (↑(τ * (Real.log n - Real.log X)) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  · intro n hn
    refine wFun_comp_div_eq_zero hX0 τ fun h => hn ?_
    have h₁ : X ≤ (n : ℝ) := h.1
    have h₂ : (n : ℝ) ≤ 2 * X := h.2
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn0
    simp only [Finset.mem_map, Finset.mem_Icc, Nat.castEmbedding_apply]
    refine ⟨n.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hn0⟩
    · rw [Nat.ceil_le, hcast]
      exact h₁
    · rw [Nat.le_floor_iff (by linarith), hcast]
      exact h₂

/-! ### The bound -/

/-- **Smoothly weighted exponential sum bound.** For every natural $j$ there is $C$ such that
for all reals $X \ge 1$ and $\tau$ with $|\tau| \ge 1$,
$$\Bigl|\sum_n w(n/X)\, n^{i\tau}\Bigr| \le C \bigl(|\tau|^{1/2} + X |\tau|^{-j}\bigr),$$
where $w$ is the smooth weight on $[1, 2]$. The proof is by Poisson summation, bounding the
zero frequency by $j$ integrations by parts, the frequencies near the stationary range by the
second derivative test and the remaining ones by two integrations by parts. -/
public theorem weightedExpSumBound : WeightedExpSumBound := by
  intro j
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_norm_fourier_wFun_zero_le j
  obtain ⟨A, hA0, hA⟩ := exists_norm_fourier_wFun_le_sqrt
  obtain ⟨B, hB0, hB⟩ := exists_norm_fourier_wFun_le_tail
  have hZs : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  set Z := ∑' m : ℤ, 1 / (m : ℝ) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun m => by positivity
  refine ⟨C₀ + 8 * A + B * Z, fun X τ hX hτ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hτ0 : τ ≠ 0 := fun h => by
    rw [h, abs_zero] at hτ
    linarith
  have hτpos : 0 < |τ| := abs_pos.mpr hτ0
  set s := Real.sqrt |τ| with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hτ
  have hs2 : s ^ 2 = |τ| := Real.sq_sqrt hτpos.le
  set t := (|τ| ^ j)⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  set F : ℤ → ℂ := fun m => 𝓕 (wFun τ) (m * X) with hF
  set K : ℤ := ⌊4 * |τ| / X⌋ with hK
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  set S : Finset ℤ := (Finset.Icc (-K) K).erase 0 with hS
  have hcard : (S.card : ℝ) * X ≤ 8 * |τ| := by
    have h0S : (0 : ℤ) ∈ Finset.Icc (-K) K := Finset.mem_Icc.mpr ⟨by omega, hK0⟩
    have hc : S.card = 2 * K.toNat := by
      rw [hS, Finset.card_erase_of_mem h0S, Int.card_Icc]
      omega
    have hKc : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK0
    have hKle : (K : ℝ) ≤ 4 * |τ| / X := Int.floor_le _
    rw [hc, Nat.cast_mul, hKc]
    rw [le_div_iff₀ hX0] at hKle
    push_cast
    linarith
  set g : ℤ → ℝ := fun m => (if m = 0 then C₀ * t else 0) +
    (if m ∈ S then A / s else 0) + B / X ^ 2 * (1 / (m : ℝ) ^ 2) with hg
  have hgsum : HasSum g (C₀ * t + S.card * (A / s) + B / X ^ 2 * Z) := by
    refine ((hasSum_ite_eq 0 _).add ?_).add (hZs.hasSum.mul_left _)
    have : HasSum (fun m : ℤ => if m ∈ S then A / s else 0)
        (∑ m ∈ S, if m ∈ S then A / s else 0) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by simp [hm]
    convert this using 1
    rw [Finset.sum_ite_of_true (fun _ h => h), Finset.sum_const, nsmul_eq_mul]
  have hle : ∀ m, ‖F m‖ ≤ g m := by
    intro m
    have hg1 : 0 ≤ (if m = 0 then C₀ * t else 0) := by split_ifs <;> positivity
    have hg2 : 0 ≤ (if m ∈ S then A / s else 0) := by split_ifs <;> positivity
    have hg3 : 0 ≤ B / X ^ 2 * (1 / (m : ℝ) ^ 2) := by positivity
    by_cases hm0 : m = 0
    · have h := hC₀ τ hτ0
      have e : g m = C₀ * t + (if m ∈ S then A / s else 0) + B / X ^ 2 * (1 / (m : ℝ) ^ 2) := by
        simp only [g, hm0, ↓reduceIte]
      have hmX : (m : ℝ) * X = 0 := by simp [hm0]
      rw [e]
      simp only [F, hmX]
      linarith
    · by_cases hmS : m ∈ S
      · have h := hA τ (m * X) hτ0
        have e : g m = (if m = 0 then C₀ * t else 0) + A / s + B / X ^ 2 * (1 / (m : ℝ) ^ 2) := by
          simp only [g, hmS, hm0, ↓reduceIte]
        rw [e]
        simp only [F]
        linarith
      · have hmK : K < |m| := by
          by_contra hc
          refine hmS ?_
          rw [hS, Finset.mem_erase, Finset.mem_Icc]
          exact ⟨hm0, abs_le.mp (not_lt.mp hc)⟩
        have hmK' : (K : ℝ) + 1 ≤ |(m : ℝ)| := by
          have : K + 1 ≤ |m| := hmK
          rw [← Int.cast_abs]
          exact_mod_cast this
        have hlt : 4 * |τ| / X < (K : ℝ) + 1 := Int.lt_floor_add_one _
        have hmX0 : (m : ℝ) * X ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hX0.ne'
        have h4 : 4 * |τ| ≤ |(m : ℝ) * X| := by
          rw [abs_mul, abs_of_pos hX0]
          have : 4 * |τ| / X ≤ |(m : ℝ)| := by linarith
          rwa [div_le_iff₀ hX0] at this
        have h := hB τ (m * X) hmX0 h4
        have e : g m = (if m = 0 then C₀ * t else 0) + 0 + B / X ^ 2 * (1 / (m : ℝ) ^ 2) := by
          simp only [g, hmS, ↓reduceIte]
        have e' : B / ((m : ℝ) * X) ^ 2 = B / X ^ 2 * (1 / (m : ℝ) ^ 2) := by
          have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
          field_simp
        rw [e]
        simp only [F]
        linarith
  have hsumm : Summable fun m => ‖F m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgsum.summable
  have htsum : ‖∑' m, F m‖ ≤ C₀ * t + S.card * (A / s) + B / X ^ 2 * Z :=
    (norm_tsum_le_tsum_norm hsumm).trans
      ((Summable.tsum_le_tsum hle hsumm hgsum.summable).trans_eq hgsum.tsum_eq)
  have hnorm : ‖weightedExpSum X τ‖ = X * ‖∑' m, F m‖ := by
    rw [weightedExpSum_eq hX, tsum_wFun_comp_div hX0, tsum_mul_left, norm_mul,
      norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le]
  have e1 : X * ((S.card : ℝ) * (A / s)) ≤ 8 * A * s := by
    have hAs : 0 ≤ A / s := by positivity
    calc X * ((S.card : ℝ) * (A / s)) = (S.card * X) * (A / s) := by ring
      _ ≤ 8 * |τ| * (A / s) := by gcongr
      _ = 8 * A * s := by
          rw [← hs2]
          field_simp
  have e2 : X * (B / X ^ 2 * Z) ≤ B * Z * s := by
    calc X * (B / X ^ 2 * Z) = B * Z * X⁻¹ := by
          field_simp
      _ ≤ B * Z * 1 := by
          gcongr
          exact inv_le_one_of_one_le₀ hX
      _ ≤ B * Z * s := by gcongr
  have hrpow1 : |τ| ^ ((1 : ℝ) / 2) = s := (Real.sqrt_eq_rpow |τ|).symm
  have hrpow2 : |τ| ^ (-(j : ℝ)) = t := by
    rw [Real.rpow_neg (abs_nonneg τ), Real.rpow_natCast]
  rw [hnorm, hrpow1, hrpow2]
  have hXt : 0 ≤ X * t := by positivity
  calc X * ‖∑' m, F m‖ ≤ X * (C₀ * t + S.card * (A / s) + B / X ^ 2 * Z) := by gcongr
    _ = C₀ * (X * t) + X * ((S.card : ℝ) * (A / s)) + X * (B / X ^ 2 * Z) := by ring
    _ ≤ C₀ * (X * t) + 8 * A * s + B * Z * s := by linarith
    _ ≤ (C₀ + 8 * A + B * Z) * (s + X * t) := by
        nlinarith [mul_nonneg hC₀0 (by linarith : (0 : ℝ) ≤ s), mul_nonneg hA0 hXt,
          mul_nonneg (mul_nonneg hB0 hZ0) hXt]

/-- **Montgomery–Halász–Huxley large values estimate.** For every $\varepsilon > 0$ there is
$C$ such that for natural $N \ge 1$, real $T \ge N$ and $V > 0$, $1$-bounded coefficients $b_n$
and every $1$-separated finite set $W \subseteq [0, T]$ on which
$|\sum_{N \le n \le 2N} b_n n^{it}| \ge V$,
$|W| \le C T^{\varepsilon} (N^2 V^{-2} + T N^4 V^{-6})$. It follows from the Halász–Montgomery
inequality and the bound for the smoothly weighted exponential sum.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1, (1.1))][guth2024largevalues], which attributes the bound with the term $T N^4 V^{-6}$ to the
Montgomery–Halász–Huxley large values estimate. -/
public theorem huxleyBound : HuxleyBound :=
  huxleyBound_of_halaszMontgomery halaszMontgomeryInequality weightedExpSumBound

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

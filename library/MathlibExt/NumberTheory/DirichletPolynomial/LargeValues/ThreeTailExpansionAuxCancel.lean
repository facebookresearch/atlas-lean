/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ThreeTailExpansionAux
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cancellation within the integrals $I_m$

This file proves the cancellation within the integrals $I_m$ of [Guth and Maynard, *New large value
estimates for Dirichlet polynomials* (Proposition 7.1)][guth2024largevalues]:
for a $T^{\varepsilon}$-separated set $W$ in an interval of length $T \ge N$ and all integers
$m_1, m_2, m_3$,
$$|I_m| \ll N^3 \int_{1/2}^{2} \int_{1/2}^{2}
\mathbf 1\bigl[|m_1 v_1 + m_2 v_2 + m_3| \le T^{\eta}/N\bigr]\,
|R_W(v_1)|\, |R_W(v_2/v_1)|\, |R_W(v_2)| \, dv_2 \, dv_1 + O(T^{-200}).$$

Writing each $\hat h_t$ as an integral and substituting $u_1 = v_1 u_3$, $u_2 = v_2 u_3$ for
fixed $u_3 > 0$, the phases $u^{it}$ combine into $R_W(v_1) R_W(v_2/v_1) R_W(1/v_2)$, which does
not depend on $u_3$, and
$$I_m = N^3 \int_{\mathbb R^2} \hat\varphi_{v_1, v_2}\bigl(N(m_1 v_1 + m_2 v_2 + m_3)\bigr)\,
R_W(v_1) R_W(v_2/v_1) R_W(1/v_2) \, dv_1 \, dv_2,$$
where $\varphi_{v_1, v_2}(u) = u^2 w(u)^2 w(v_1 u)^2 w(v_2 u)^2$ vanishes unless
$v_1, v_2 \in [1/2, 2]$. The Fourier transform of $\varphi_{v_1, v_2}$ is at most $4$, and it is
$O_j(|\xi|^{-j})$ uniformly in $v_1, v_2$, which makes the region
$|m_1 v_1 + m_2 v_2 + m_3| > T^{\eta}/N$ negligible.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform Real

/-! ### Exponentials of imaginary arguments -/

-- `e^{iθ}` for real `θ`.
private def eI (θ : ℝ) : ℂ := cexp ((θ : ℂ) * I)

private theorem eI_mul_eI (x y : ℝ) : eI x * eI y = eI (x + y) := by
  simp only [eI, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_eI (θ : ℝ) : ‖eI θ‖ = 1 := norm_exp_ofReal_mul_I θ

private theorem conj_eI (θ : ℝ) : starRingEnd ℂ (eI θ) = eI (-θ) := by
  simp only [eI, ← exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

private theorem measurable_eI : Measurable eI := by
  unfold eI
  fun_prop

private theorem fourierChar_eq_eI (x : ℝ) : ((𝐞 x : Circle) : ℂ) = eI (2 * π * x) :=
  Real.fourierChar_apply x

private theorem hFun_eq_eI (t u : ℝ) :
    hFun t u = ((weight u ^ 2 : ℝ) : ℂ) * eI (t * Real.log u) := by
  unfold hFun eI
  rcases le_or_gt u 0 with hu | hu
  · rw [weight_eq_zero_of_notMem fun h => by linarith [h.1]]
    simp
  · rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← ofReal_log hu.le]
    congr 2
    push_cast
    ring

/-! ### The exponential sum $R_W$ -/

-- The exponential sum `∑_{t ∈ W} e^{itx}`.
private def expSumLog (W : Finset ℝ) (x : ℝ) : ℂ := ∑ t ∈ W, eI (t * x)

private theorem expSum_eq_expSumLog (W : Finset ℝ) {v : ℝ} (hv : v ≠ 0) :
    expSum W v = expSumLog W (Real.log |v|) := by
  unfold expSum expSumLog eI
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (abs_ne_zero.mpr hv)),
    ← ofReal_log (abs_nonneg v)]
  congr 1
  push_cast
  ring

private theorem norm_expSumLog_neg (W : Finset ℝ) (x : ℝ) :
    ‖expSumLog W (-x)‖ = ‖expSumLog W x‖ := by
  rw [← Complex.norm_conj (expSumLog W x)]
  unfold expSumLog
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [conj_eI]
  ring_nf

/-- **Measurability of $R_W$.** For every finite set $W$ of reals, $v \mapsto R_W(v)$ is
measurable. -/
public theorem measurable_expSum (W : Finset ℝ) : Measurable (expSum W) := by
  unfold expSum
  fun_prop

/-- **Continuity of $R_W$ on the positive reals.** For every finite set $W$ of reals,
$v \mapsto R_W(v)$ is continuous on $(0, \infty)$. -/
public theorem continuousOn_expSum (W : Finset ℝ) : ContinuousOn (expSum W) (Set.Ioi 0) := by
  have h : ContinuousOn (fun v => expSumLog W (Real.log |v|)) (Set.Ioi 0) := by
    intro v hv
    have hv0 : |v| ≠ 0 := abs_ne_zero.mpr (ne_of_gt hv)
    refine ContinuousAt.continuousWithinAt ?_
    unfold expSumLog eI
    refine tendsto_finsetSum _ fun t _ => ?_
    refine Complex.continuous_exp.continuousAt.comp ?_
    refine ContinuousAt.mul ?_ continuousAt_const
    refine continuous_ofReal.continuousAt.comp ?_
    exact continuousAt_const.mul ((Real.continuousAt_log hv0).comp continuous_abs.continuousAt)
  exact h.congr fun v hv => expSum_eq_expSumLog W (ne_of_gt hv)

/-! ### The integrand in the variables $(u_3, v_1, v_2)$ -/

-- The amplitude `u² w(u)² w(v₁ u)² w(v₂ u)²`.
private def ampl (v₁ v₂ u : ℝ) : ℂ :=
  ((u ^ 2 * weight u ^ 2 * weight (v₁ * u) ^ 2 * weight (v₂ * u) ^ 2 : ℝ) : ℂ)

private theorem continuous_ampl : Continuous fun z : ℝ × (ℝ × ℝ) => ampl z.2.1 z.2.2 z.1 := by
  unfold ampl
  have hw := contDiff_weight.continuous
  fun_prop

private theorem mem_of_weight_mul_ne_zero' {v u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (h : weight (v * u) ≠ 0) : v ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have hvu : v * u ∈ Set.Icc (1 : ℝ) 2 := by
    by_contra hc
    exact h (weight_eq_zero_of_notMem hc)
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨h1, h2⟩ := hvu
  constructor <;> nlinarith

private theorem ampl_ne_zero {v₁ v₂ u : ℝ} (h : ampl v₁ v₂ u ≠ 0) :
    u ∈ Set.Icc (1 : ℝ) 2 ∧ v₁ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ v₂ ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  simp only [ampl, ne_eq, ofReal_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    not_or] at h
  obtain ⟨⟨⟨-, hw⟩, hw₁⟩, hw₂⟩ := h
  have hu : u ∈ Set.Icc (1 : ℝ) 2 := by
    by_contra hc
    exact hw (weight_eq_zero_of_notMem hc)
  exact ⟨hu, mem_of_weight_mul_ne_zero' hu hw₁, mem_of_weight_mul_ne_zero' hu hw₂⟩

private theorem norm_ampl_le (v₁ v₂ u : ℝ) : ‖ampl v₁ v₂ u‖ ≤ 4 := by
  by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
  · simp only [ampl, Complex.norm_real, Real.norm_eq_abs]
    have w0 := weight_nonneg u
    have w1 := weight_le_one u
    have a0 := weight_nonneg (v₁ * u)
    have a1 := weight_le_one (v₁ * u)
    have b0 := weight_nonneg (v₂ * u)
    have b1 := weight_le_one (v₂ * u)
    rw [abs_of_nonneg (by positivity)]
    have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
    calc u ^ 2 * weight u ^ 2 * weight (v₁ * u) ^ 2 * weight (v₂ * u) ^ 2
        ≤ 4 * 1 * 1 * 1 := by
          gcongr
          · exact pow_le_one₀ w0 w1
          · exact pow_le_one₀ a0 a1
          · exact pow_le_one₀ b0 b1
      _ = 4 := by norm_num
  · have : ampl v₁ v₂ u = 0 := by
      by_contra h
      exact hu (ampl_ne_zero h).1
    rw [this, norm_zero]
    norm_num

-- The linear form `m₁ v₁ + m₂ v₂ + m₃`.
private def linForm (m₁ m₂ m₃ : ℤ) (p : ℝ × ℝ) : ℝ := m₁ * p.1 + m₂ * p.2 + m₃

-- The oscillating amplitude `e(-N (m₁ v₁ + m₂ v₂ + m₃) u₃) φ_{v₁, v₂}(u₃)`.
private def kernel (N : ℕ) (m₁ m₂ m₃ : ℤ) (z : ℝ × (ℝ × ℝ)) : ℂ :=
  ((𝐞 (-(z.1 * (N * linForm m₁ m₂ m₃ z.2))) : Circle) : ℂ) * ampl z.2.1 z.2.2 z.1

-- The phase `v₁^{ia} v₂^{ib}`.
private def phase2 (a b : ℝ) (p : ℝ × ℝ) : ℂ := eI (a * Real.log p.1 + b * Real.log p.2)

-- The box outside of which the kernel vanishes.
private def box : Set (ℝ × (ℝ × ℝ)) :=
  Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2)

private theorem kernel_eq_zero {N : ℕ} {m₁ m₂ m₃ : ℤ} {z : ℝ × (ℝ × ℝ)} (hz : z ∉ box) :
    kernel N m₁ m₂ m₃ z = 0 := by
  have : ampl z.2.1 z.2.2 z.1 = 0 := by
    by_contra h
    obtain ⟨h1, h2, h3⟩ := ampl_ne_zero h
    exact hz ⟨h1, h2, h3⟩
  simp [kernel, this]

private theorem norm_kernel_le (N : ℕ) (m₁ m₂ m₃ : ℤ) (z : ℝ × (ℝ × ℝ)) :
    ‖kernel N m₁ m₂ m₃ z‖ ≤ 4 := by
  rw [kernel, norm_mul, Circle.norm_coe, one_mul]
  exact norm_ampl_le _ _ _

private theorem continuous_kernel (N : ℕ) (m₁ m₂ m₃ : ℤ) : Continuous (kernel N m₁ m₂ m₃) := by
  unfold kernel linForm
  have := continuous_ampl
  fun_prop

private theorem integrable_kernel_mul (N : ℕ) (m₁ m₂ m₃ : ℤ) {f : ℝ × ℝ → ℂ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ p, ‖f p‖ ≤ B) :
    Integrable fun z : ℝ × (ℝ × ℝ) => kernel N m₁ m₂ m₃ z * f z.2 := by
  have hbox : MeasurableSet box :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hfin : volume box ≠ ⊤ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne
  refine Integrable.mono' (g := box.indicator fun _ => 4 * B)
    ((integrableOn_const hfin).integrable_indicator hbox)
    ((continuous_kernel N m₁ m₂ m₃).measurable.mul (hf.comp measurable_snd)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ box
  · rw [Set.indicator_of_mem hz, norm_mul]
    exact mul_le_mul (norm_kernel_le _ _ _ _ _) (hB _) (norm_nonneg _) (by norm_num)
  · rw [Set.indicator_of_notMem hz, kernel_eq_zero hz, zero_mul, norm_zero]

/-! ### The integral representation of $I_m$ -/

-- Substitution `x = v u` for `u > 0`.
private theorem integral_eq_mul_integral_comp (g : ℝ → ℂ) {u : ℝ} (hu : 0 < u) :
    ∫ y, g y = (u : ℂ) * ∫ x, g (x * u) := by
  rw [Measure.integral_comp_mul_right, abs_of_pos (inv_pos.mpr hu), Complex.real_smul,
    ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hu.ne', ofReal_one, one_mul]

-- The integrand after the substitution, for `u₃ > 0`.
private theorem integrand_eq (N : ℕ) (m₁ m₂ m₃ : ℤ) {a b c : ℝ} (habc : a + b + c = 0) {u : ℝ}
    (hu : 0 < u) (v₁ v₂ : ℝ) :
    ((𝐞 (-(u * (m₃ * N))) : Circle) : ℂ) * hFun c u * ((u : ℂ) * (u : ℂ)) *
        (((𝐞 (-(v₁ * u * (m₁ * N))) : Circle) : ℂ) * hFun a (v₁ * u)) *
        (((𝐞 (-(v₂ * u * (m₂ * N))) : Circle) : ℂ) * hFun b (v₂ * u)) =
      kernel N m₁ m₂ m₃ (u, (v₁, v₂)) * phase2 a b (v₁, v₂) := by
  rcases le_or_gt v₁ 0 with h₁ | h₁
  · have h0 : hFun a (v₁ * u) = 0 :=
      hFun_eq_zero_of_notMem a fun h => by nlinarith [h.1]
    have h0' : ampl v₁ v₂ u = 0 := by
      simp [ampl, weight_eq_zero_of_notMem (x := v₁ * u) fun h => by nlinarith [h.1]]
    simp [h0, kernel, h0']
  rcases le_or_gt v₂ 0 with h₂ | h₂
  · have h0 : hFun b (v₂ * u) = 0 :=
      hFun_eq_zero_of_notMem b fun h => by nlinarith [h.1]
    have h0' : ampl v₁ v₂ u = 0 := by
      simp [ampl, weight_eq_zero_of_notMem (x := v₂ * u) fun h => by nlinarith [h.1]]
    simp [h0, kernel, h0']
  simp only [kernel, ampl, phase2, linForm, hFun_eq_eI, fourierChar_eq_eI]
  have e : eI (2 * π * -(u * (m₃ * N))) * eI (c * Real.log u) *
      eI (2 * π * -(v₁ * u * (m₁ * N))) * eI (a * Real.log (v₁ * u)) *
      eI (2 * π * -(v₂ * u * (m₂ * N))) * eI (b * Real.log (v₂ * u)) =
      eI (2 * π * -(u * (N * (m₁ * v₁ + m₂ * v₂ + m₃)))) *
        eI (a * Real.log v₁ + b * Real.log v₂) := by
    simp only [eI_mul_eI]
    congr 1
    rw [Real.log_mul h₁.ne' hu.ne', Real.log_mul h₂.ne' hu.ne',
      show c = -a - b by linarith]
    ring
  push_cast
  linear_combination ((u : ℂ) ^ 2 * (weight u : ℂ) ^ 2 * (weight (v₁ * u) : ℂ) ^ 2 *
    (weight (v₂ * u) : ℂ) ^ 2) * e

private theorem integrable_kernel_slice (N : ℕ) (m₁ m₂ m₃ : ℤ) (u : ℝ) {f : ℝ × ℝ → ℂ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ p, ‖f p‖ ≤ B) :
    Integrable fun p : ℝ × ℝ => kernel N m₁ m₂ m₃ (u, p) * f p := by
  set Q : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2 with hQ
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume Q ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine Integrable.mono' (g := Q.indicator fun _ => 4 * B)
    ((integrableOn_const hfin).integrable_indicator hQm)
    (((continuous_kernel N m₁ m₂ m₃).comp (continuous_const.prodMk continuous_id)).measurable.mul
      hf).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ Q
  · rw [Set.indicator_of_mem hp, norm_mul]
    exact mul_le_mul (norm_kernel_le _ _ _ _ _) (hB _) (norm_nonneg _) (by norm_num)
  · have : (u, p) ∉ box := fun h => hp h.2
    rw [Set.indicator_of_notMem hp, kernel_eq_zero this, zero_mul, norm_zero]

private theorem measurable_phase2 (a b : ℝ) : Measurable (phase2 a b) := by
  unfold phase2
  exact measurable_eI.comp (by fun_prop)

-- One term of `I_m` as an integral over `(u₃, v₁, v₂)`.
private theorem fourier_mul_fourier_mul_fourier (N : ℕ) (m₁ m₂ m₃ : ℤ) {a b c : ℝ}
    (habc : a + b + c = 0) :
    𝓕 (hFun a) (m₁ * N) * 𝓕 (hFun b) (m₂ * N) * 𝓕 (hFun c) (m₃ * N) =
      ∫ z, kernel N m₁ m₂ m₃ z * phase2 a b z.2 := by
  have hint := integrable_kernel_mul N m₁ m₂ m₃ (measurable_phase2 a b) (B := 1)
    fun p => by rw [phase2, norm_eI]
  have hint' : ∀ u, Integrable fun p => kernel N m₁ m₂ m₃ (u, p) * phase2 a b p := fun u =>
    integrable_kernel_slice N m₁ m₂ m₃ u (measurable_phase2 a b) (B := 1)
      fun p => by rw [phase2, norm_eI]
  have hpt : ∀ u, ((𝐞 (-(u * (m₃ * N))) : Circle) : ℂ) * hFun c u *
      (𝓕 (hFun a) (m₁ * N) * 𝓕 (hFun b) (m₂ * N)) =
      ∫ p, kernel N m₁ m₂ m₃ (u, p) * phase2 a b p := by
    intro u
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ (hint' u)]
    rcases le_or_gt u 0 with hu | hu
    · have h0 : hFun c u = 0 := hFun_eq_zero_of_notMem c fun h => by linarith [h.1]
      have h1 : ∀ v₁ v₂ : ℝ, kernel N m₁ m₂ m₃ (u, (v₁, v₂)) = 0 := fun v₁ v₂ => by
        simp [kernel, ampl, weight_eq_zero_of_notMem (x := u) fun h => by linarith [h.1]]
      simp [h0, h1]
    · have hA : 𝓕 (hFun a) (m₁ * N) =
          (u : ℂ) * ∫ x, ((𝐞 (-(x * u * (m₁ * N))) : Circle) : ℂ) * hFun a (x * u) := by
        rw [Real.fourier_real_eq]
        simp only [Circle.smul_def, smul_eq_mul]
        exact integral_eq_mul_integral_comp
          (fun y => ((𝐞 (-(y * (m₁ * N))) : Circle) : ℂ) * hFun a y) hu
      have hB : 𝓕 (hFun b) (m₂ * N) =
          (u : ℂ) * ∫ x, ((𝐞 (-(x * u * (m₂ * N))) : Circle) : ℂ) * hFun b (x * u) := by
        rw [Real.fourier_real_eq]
        simp only [Circle.smul_def, smul_eq_mul]
        exact integral_eq_mul_integral_comp
          (fun y => ((𝐞 (-(y * (m₂ * N))) : Circle) : ℂ) * hFun b y) hu
      rw [hA, hB]
      set K : ℂ := ((𝐞 (-(u * (m₃ * N))) : Circle) : ℂ) * hFun c u with hK
      set F₁ : ℝ → ℂ := fun x => ((𝐞 (-(x * u * (m₁ * N))) : Circle) : ℂ) * hFun a (x * u)
        with hF₁
      set F₂ : ℝ → ℂ := fun x => ((𝐞 (-(x * u * (m₂ * N))) : Circle) : ℂ) * hFun b (x * u)
        with hF₂
      calc K * ((u : ℂ) * (∫ x, F₁ x) * ((u : ℂ) * ∫ x, F₂ x))
          = ∫ v₁, ∫ v₂, K * ((u : ℂ) * (u : ℂ)) * F₁ v₁ * F₂ v₂ := by
            simp only [integral_const_mul, integral_mul_const]
            ring
        _ = _ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun v₁ => ?_)
            refine integral_congr_ae (Filter.Eventually.of_forall fun v₂ => ?_)
            exact integrand_eq N m₁ m₂ m₃ habc hu v₁ v₂
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), integral_prod _ hint]
  simp_rw [← hpt]
  rw [integral_mul_const, Real.fourier_real_eq (hFun c)]
  simp only [Circle.smul_def, smul_eq_mul]
  ring

-- The sum over `W³` of the phases.
private def phaseSum (W : Finset ℝ) (p : ℝ × ℝ) : ℂ :=
  ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, phase2 (t₁ - t₂) (t₂ - t₃) p

-- The integral representation of `I_m` over `(v₁, v₂)`.
private theorem cubicFourierTerm_eq_integral (N : ℕ) (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) :
    cubicFourierTerm N W m₁ m₂ m₃ = (N : ℂ) ^ 3 * ∫ p : ℝ × ℝ,
      𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p) * phaseSum W p := by
  have hint : ∀ a b : ℝ,
      Integrable fun z : ℝ × (ℝ × ℝ) => kernel N m₁ m₂ m₃ z * phase2 a b z.2 := fun a b =>
    integrable_kernel_mul N m₁ m₂ m₃ (measurable_phase2 a b) (B := 1)
      fun p => by rw [phase2, norm_eI]
  have hsum : ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, 𝓕 (hFun (t₁ - t₂)) (m₁ * N) *
      𝓕 (hFun (t₂ - t₃)) (m₂ * N) * 𝓕 (hFun (t₃ - t₁)) (m₃ * N) =
      ∫ z, kernel N m₁ m₂ m₃ z * phaseSum W z.2 := by
    simp only [phaseSum, Finset.mul_sum]
    rw [integral_finsetSum _ fun t₁ _ => integrable_finsetSum _ fun t₂ _ =>
      integrable_finsetSum _ fun t₃ _ => hint _ _]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [integral_finsetSum _ fun t₂ _ => integrable_finsetSum _ fun t₃ _ => hint _ _]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [integral_finsetSum _ fun t₃ _ => hint _ _]
    refine Finset.sum_congr rfl fun t₃ _ => ?_
    exact fourier_mul_fourier_mul_fourier N m₁ m₂ m₃ (by ring)
  have hS : Measurable (phaseSum W) := by
    unfold phaseSum
    have := measurable_phase2
    fun_prop
  have hSb : ∀ p, ‖phaseSum W p‖ ≤ (W.card : ℝ) ^ 3 := by
    intro p
    unfold phaseSum
    refine (norm_sum_le _ _).trans ?_
    rw [pow_succ, mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t₁ _ => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [pow_two, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t₂ _ => ?_
    refine (norm_sum_le _ _).trans ?_
    simp [phase2, norm_eI]
  have hint2 := integrable_kernel_mul N m₁ m₂ m₃ hS hSb
  rw [cubicFourierTerm, hsum, Measure.volume_eq_prod ℝ (ℝ × ℝ), integral_prod_symm _ hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [integral_mul_const, Real.fourier_real_eq]
  simp only [kernel, Circle.smul_def, smul_eq_mul]

/-! ### The bound -/

private theorem phaseSum_eq (W : Finset ℝ) (p : ℝ × ℝ) :
    phaseSum W p = expSumLog W (Real.log p.1) * expSumLog W (Real.log p.2 - Real.log p.1) *
      expSumLog W (-Real.log p.2) := by
  symm
  rw [expSumLog, expSumLog, expSumLog, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₃ _ => ?_
  rw [phase2, eI_mul_eI, eI_mul_eI]
  congr 1
  ring

private theorem norm_phaseSum (W : Finset ℝ) {p : ℝ × ℝ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) :
    ‖phaseSum W p‖ = ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖ := by
  rw [phaseSum_eq, norm_mul, norm_mul, norm_expSumLog_neg, expSum_eq_expSumLog W h₁.ne',
    expSum_eq_expSumLog W (div_pos h₂ h₁).ne', expSum_eq_expSumLog W h₂.ne', abs_of_pos h₁,
    abs_of_pos h₂, abs_of_pos (div_pos h₂ h₁), Real.log_div h₂.ne' h₁.ne']

private theorem fourier_ampl_eq_zero {p : ℝ × ℝ}
    (hp : p ∉ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2) (ξ : ℝ) :
    𝓕 (fun u => ampl p.1 p.2 u) ξ = 0 := by
  have : (fun u => ampl p.1 p.2 u) = fun _ => 0 := funext fun u => by
    by_contra h
    obtain ⟨-, h1, h2⟩ := ampl_ne_zero h
    exact hp ⟨h1, h2⟩
  rw [this, Real.fourier_real_eq]
  simp

private theorem card_le_two_mul' {W : Finset ℝ} {T T₀ ε : ℝ} (hT : 1 ≤ T) (hε : 0 < ε)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W (T ^ ε)) :
    (W.card : ℝ) ≤ 2 * T := by
  have h1 : Separated W 1 := fun s hs t ht hst =>
    (Real.one_le_rpow hT hε.le).trans (hsep s hs t ht hst)
  have := card_le_add_one_of_separated (by linarith) hW h1
  linarith

-- The square `[1/2, 2]²`.
private def sq : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2

private theorem measurableSet_sq : MeasurableSet sq := measurableSet_Icc.prod measurableSet_Icc

private theorem volume_sq_ne_top : volume sq ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

private theorem volume_real_sq : (volume : Measure (ℝ × ℝ)).real sq = 9 / 4 := by
  rw [Measure.real, Measure.volume_eq_prod, sq, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

-- The integrand of the bound, restricted by the size of the linear form.
private def cutIntegrand (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if |(m₁ : ℝ) * p.1 + m₂ * p.2 + m₃| ≤ δ then
    ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖ else 0

private theorem cutIntegrand_nonneg (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ : ℝ) (p : ℝ × ℝ) :
    0 ≤ cutIntegrand W m₁ m₂ m₃ δ p := by
  unfold cutIntegrand
  split_ifs
  · positivity
  · exact le_rfl

private theorem cutIntegrand_le (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ sq) : cutIntegrand W m₁ m₂ m₃ δ p ≤ (W.card : ℝ) ^ 3 := by
  obtain ⟨⟨h11, -⟩, ⟨h21, -⟩⟩ := hp
  have hp1 : 0 < p.1 := by linarith
  have hp2 : 0 < p.2 := by linarith
  unfold cutIntegrand
  split_ifs
  · have hR1 := norm_expSum_le_card W p.1
    have hR2 := norm_expSum_le_card W (p.2 / p.1)
    have hR3 := norm_expSum_le_card W p.2
    calc ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖
        ≤ (W.card : ℝ) * W.card * W.card := by gcongr
      _ = (W.card : ℝ) ^ 3 := by ring
  · positivity

private theorem integrableOn_cutIntegrand (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ : ℝ) :
    IntegrableOn (cutIntegrand W m₁ m₂ m₃ δ) sq := by
  have hgm : Measurable (cutIntegrand W m₁ m₂ m₃ δ) := by
    have := measurable_expSum W
    unfold cutIntegrand
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
      measurable_const
  refine Integrable.mono' (integrableOn_const volume_sq_ne_top (C := (W.card : ℝ) ^ 3))
    hgm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_sq).mpr
      (Filter.Eventually.of_forall fun p hp => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (cutIntegrand_nonneg _ _ _ _ _ _)]
  exact cutIntegrand_le W m₁ m₂ m₃ δ hp

private theorem setIntegral_sq_eq (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ c : ℝ) :
    ∫ p in sq, (cutIntegrand W m₁ m₂ m₃ δ p + c) =
      ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) + c := by
  have h : IntegrableOn (fun p => cutIntegrand W m₁ m₂ m₃ δ p + c) sq :=
    Integrable.add (integrableOn_cutIntegrand W m₁ m₂ m₃ δ) (integrableOn_const volume_sq_ne_top)
  rw [Measure.volume_eq_prod, sq, setIntegral_prod _ h]
  simp only [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2),
    integral_Icc_eq_integral_Ioc, cutIntegrand]

private theorem setIntegral_sq_eq' (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ : ℝ) :
    ∫ p in sq, cutIntegrand W m₁ m₂ m₃ δ p =
      ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) := by
  rw [Measure.volume_eq_prod, sq, setIntegral_prod _ (integrableOn_cutIntegrand W m₁ m₂ m₃ δ)]
  simp only [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2),
    integral_Icc_eq_integral_Ioc, cutIntegrand]

-- Adding a constant to the integrand of the double integral.
private theorem doubleIntegral_add_const (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) (δ c : ℝ) :
    ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) + c =
      (∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0)) + c * (9 / 4) := by
  rw [← setIntegral_sq_eq, ← setIntegral_sq_eq',
    integral_add (integrableOn_cutIntegrand W m₁ m₂ m₃ δ) (integrableOn_const volume_sq_ne_top),
    setIntegral_const, volume_real_sq, smul_eq_mul]
  ring

/-- **Cancellation within the integrals $I_m$, with the error term outside the integral.** For
all $\varepsilon, \eta > 0$ there is $C \ge 4$ such that for natural $N \ge 1$, real $T \ge N$,
every finite set $W$ contained in an interval of length $T$ and $T^{\varepsilon}$-separated, and
all integers $m_1, m_2, m_3$,
$$|I_m| \le C N^3 \int_{1/2}^{2} \int_{1/2}^{2}
\mathbf 1\bigl[|m_1 v_1 + m_2 v_2 + m_3| \le T^{\eta}/N\bigr]\,
|R_W(v_1)|\, |R_W(v_2/v_1)|\, |R_W(v_2)| \, dv_2 \, dv_1 + C T^{-200}.$$ -/
public theorem norm_cubicFourierTerm_le (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ) (m₁ m₂ m₃ : ℤ),
      1 ≤ N → (N : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
      ‖cubicFourierTerm N W m₁ m₂ m₃‖ ≤
        C * (N : ℝ) ^ 3 * (∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
          (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ T ^ η / N then
            ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0)) +
        C * T ^ (-200 : ℝ) := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 206 ≤ η * j := by
    refine ⟨⌈206 / η⌉₊, ?_⟩
    have := Nat.le_ceil (206 / η)
    rw [div_le_iff₀ hη] at this
    linarith
  obtain ⟨K, hK⟩ := exists_bound_fourier_amplitude j
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  refine ⟨max 4 (18 * K'), le_max_left _ _, fun N T T₀ W m₁ m₂ m₃ hN hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hcard := card_le_two_mul' hT1 hε hW hsep
  set g := cutIntegrand W m₁ m₂ m₃ (T ^ η / N) with hg
  set c : ℝ := 8 * K' * T ^ (-203 : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  -- The pointwise bound.
  have hpt : ∀ p : ℝ × ℝ, ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p) *
      phaseSum W p‖ ≤ sq.indicator (fun p => 4 * g p + c) p := by
    intro p
    by_cases hp : p ∈ sq
    · rw [Set.indicator_of_mem hp, norm_mul]
      have hp1 : 0 < p.1 := by linarith [hp.1.1]
      have hp2 : 0 < p.2 := by linarith [hp.2.1]
      rw [norm_phaseSum W hp1 hp2]
      have hP0 : 0 ≤ ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖ := by
        positivity
      have hP : ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖ ≤ 8 * T ^ 3 := by
        have hR1 := (norm_expSum_le_card W p.1).trans hcard
        have hR2 := (norm_expSum_le_card W (p.2 / p.1)).trans hcard
        have hR3 := (norm_expSum_le_card W p.2).trans hcard
        calc ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖
            ≤ (2 * T) * (2 * T) * (2 * T) := by gcongr
          _ = 8 * T ^ 3 := by ring
      by_cases hcond : |(m₁ : ℝ) * p.1 + m₂ * p.2 + m₃| ≤ T ^ η / N
      · have hg' : g p = ‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖ := by
          simp [hg, cutIntegrand, hcond]
        rw [hg']
        have h4 : ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p)‖ ≤ 4 :=
          norm_fourier_amplitude_le p.1 p.2 (N * linForm m₁ m₂ m₃ p)
        nlinarith [mul_le_mul_of_nonneg_right h4 hP0]
      · have hg' : g p = 0 := by simp [hg, cutIntegrand, hcond]
        rw [hg', mul_zero, zero_add]
        have hlarge : T ^ η < |(N : ℝ) * linForm m₁ m₂ m₃ p| := by
          rw [not_le, div_lt_iff₀ (by positivity)] at hcond
          rw [abs_mul, Nat.abs_cast, mul_comm]
          simpa [linForm] using hcond
        have hF : ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p)‖ ≤
            K' * T ^ (-206 : ℝ) := by
          have h1 := hK p.1 p.2 (N * linForm m₁ m₂ m₃ p)
          have hpow : T ^ (206 : ℝ) ≤ |(N : ℝ) * linForm m₁ m₂ m₃ p| ^ j := by
            calc T ^ (206 : ℝ) ≤ T ^ (η * j) := Real.rpow_le_rpow_of_exponent_le hT1 hj
              _ = (T ^ η) ^ j := by rw [Real.rpow_mul hT0.le, Real.rpow_natCast]
              _ ≤ _ := pow_le_pow_left₀ (by positivity) hlarge.le j
          have hTpos : 0 < T ^ (206 : ℝ) := by positivity
          rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, le_div_iff₀ hTpos]
          calc ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p)‖ * T ^ (206 : ℝ)
              ≤ ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p)‖ *
                |(N : ℝ) * linForm m₁ m₂ m₃ p| ^ j := by gcongr
            _ ≤ K := h1
            _ ≤ K' := le_max_left _ _
        calc ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p)‖ *
              (‖expSum W p.1‖ * ‖expSum W (p.2 / p.1)‖ * ‖expSum W p.2‖)
            ≤ (K' * T ^ (-206 : ℝ)) * (8 * T ^ 3) :=
              mul_le_mul hF hP hP0 (by positivity)
          _ = 8 * K' * (T ^ ((3 : ℕ) : ℝ) * T ^ (-206 : ℝ)) := by
              rw [Real.rpow_natCast]
              ring
          _ = c := by
              rw [← Real.rpow_add hT0, hc]
              norm_num
    · rw [Set.indicator_of_notMem hp, fourier_ampl_eq_zero hp, zero_mul, norm_zero]
  -- Integrating the pointwise bound.
  have hgint := integrableOn_cutIntegrand W m₁ m₂ m₃ (T ^ η / N)
  have h4g : IntegrableOn (fun p => 4 * g p) sq := hgint.const_mul 4
  have hcon : IntegrableOn (fun _ : ℝ × ℝ => c) sq := integrableOn_const volume_sq_ne_top
  have hsum : IntegrableOn (fun p => 4 * g p + c) sq := Integrable.add h4g hcon
  have hmaj : Integrable (sq.indicator fun p => 4 * g p + c) :=
    hsum.integrable_indicator measurableSet_sq
  set X := ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
      (if |(m₁ : ℝ) * v₁ + m₂ * v₂ + m₃| ≤ T ^ η / N then
        ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) with hXdef
  have hX : ∫ p in sq, g p = X := setIntegral_sq_eq' W m₁ m₂ m₃ (T ^ η / N)
  have hX0 : 0 ≤ X := by
    rw [← hX]
    exact setIntegral_nonneg measurableSet_sq fun p _ => cutIntegrand_nonneg _ _ _ _ _ _
  have hint_le : ∫ p : ℝ × ℝ, ‖𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p) *
      phaseSum W p‖ ≤ 4 * X + c * (9 / 4) := by
    calc _ ≤ ∫ p, sq.indicator (fun p => 4 * g p + c) p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hmaj
            (Filter.Eventually.of_forall hpt)
      _ = 4 * X + c * (9 / 4) := by
          rw [integral_indicator measurableSet_sq, integral_add h4g hcon,
            integral_const_mul, hX, setIntegral_const, volume_real_sq, smul_eq_mul]
          ring
  have hT3 : T ^ 3 * T ^ (-203 : ℝ) = T ^ (-200 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hT0]
    norm_num
  rw [cubicFourierTerm_eq_integral, norm_mul, norm_pow, Complex.norm_natCast]
  calc (N : ℝ) ^ 3 * ‖∫ p : ℝ × ℝ, 𝓕 (fun u => ampl p.1 p.2 u) (N * linForm m₁ m₂ m₃ p) *
        phaseSum W p‖
      ≤ (N : ℝ) ^ 3 * (4 * X + c * (9 / 4)) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_le)
          (by positivity)
    _ = 4 * (N : ℝ) ^ 3 * X + 18 * K' * ((N : ℝ) ^ 3 * T ^ (-203 : ℝ)) := by
        rw [hc]
        ring
    _ ≤ max 4 (18 * K') * (N : ℝ) ^ 3 * X + max 4 (18 * K') * T ^ (-200 : ℝ) := by
        have h1 : 4 * (N : ℝ) ^ 3 * X ≤ max 4 (18 * K') * (N : ℝ) ^ 3 * X := by
          gcongr
          exact le_max_left _ _
        have h2 : 18 * K' * ((N : ℝ) ^ 3 * T ^ (-203 : ℝ)) ≤
            max 4 (18 * K') * T ^ (-200 : ℝ) := by
          calc 18 * K' * ((N : ℝ) ^ 3 * T ^ (-203 : ℝ))
              ≤ 18 * K' * (T ^ 3 * T ^ (-203 : ℝ)) := by gcongr
            _ = 18 * K' * T ^ (-200 : ℝ) := by rw [hT3]
            _ ≤ max 4 (18 * K') * T ^ (-200 : ℝ) := by
                gcongr
                exact le_max_right _ _
        linarith

/-- **Cancellation within the integrals $I_m$.** For all
$\varepsilon, \eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$, every
finite set $W$ contained in an interval of length $T$ and $T^{\varepsilon}$-separated, and all
integers $m_1, m_2, m_3$,
$$|I_m| \le C N^3 \int_{1/2}^{2} \int_{1/2}^{2}
\Bigl(\mathbf 1\bigl[|m_1 v_1 + m_2 v_2 + m_3| \le T^{\eta}/N\bigr]\,
|R_W(v_1)|\, |R_W(v_2/v_1)|\, |R_W(v_2)| + C T^{-200}\Bigr) \, dv_2 \, dv_1.$$
The error term $C T^{-200}$ can also be placed outside the integral.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 7.1)][guth2024largevalues]. -/
public theorem keyCancellationBound : KeyCancellationBound := by
  intro ε hε η hη
  obtain ⟨C, hC4, hC⟩ := norm_cubicFourierTerm_le ε hε η hη
  refine ⟨C, fun N T T₀ W m₁ m₂ m₃ hN hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0 : 0 < T := by linarith
  have hTp : 0 ≤ T ^ (-200 : ℝ) := by positivity
  have hN31 : 1 ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
  rw [doubleIntegral_add_const]
  refine (hC N T T₀ W m₁ m₂ m₃ hN hNT hW hsep).trans ?_
  have h1 : 1 ≤ C * (N : ℝ) ^ 3 * (9 / 4) := by nlinarith
  have h2 : C * T ^ (-200 : ℝ) ≤ C * (N : ℝ) ^ 3 * (C * T ^ (-200 : ℝ) * (9 / 4)) := by
    calc C * T ^ (-200 : ℝ) = 1 * (C * T ^ (-200 : ℝ)) := by ring
      _ ≤ (C * (N : ℝ) ^ 3 * (9 / 4)) * (C * T ^ (-200 : ℝ)) := by
          gcongr
      _ = _ := by ring
  nlinarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ApproxFunctionalEquationAux
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The approximate functional equation

For real $t$ let $h_t(u) = w(u)^2 u^{it}$, where $w$ is the smooth weight on $[1, 2]$, and let
$\hat h_t(\xi) = \int e^{-2\pi i u \xi} h_t(u)\, du$. This file proves the approximate
functional equation of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 6.2)][guth2024largevalues]:
for $1 \le X \le T$, $T^{\varepsilon} \le |t| \le T$ and
$T^{\eta} |t| / X \le M \le T^2$,
$$\Bigl|\sum_{m \ne 0} \hat h_t(mX)\Bigr| \ll_{\varepsilon, \eta, A} |t|^{-1/2}
\int_{-T^{\eta}}^{T^{\eta}} \Bigl|\sum_{1 \le m \le M} m^{-i(t + u)}\Bigr| \, du + T^{-A}.$$

The proof follows the paper, with the Mellin inversion of $w^2$ written as a Fourier inversion
in logarithmic coordinates. Let $\varphi(v) = w(e^v)^2 e^v$, a smooth function supported on
$[0, 1]$, and $N = \lfloor M \rfloor$.

* The terms with $|m| > N$ satisfy $|m| X > T^{\eta} |t|$, so they are $O(T^{-A})$ by the decay
  of $\hat h_t$ in the frequency.
* For $1 \le m \le N$ and $c = \pm 1$ the substitution $u = e^{x}/(mX)$ gives
  $\hat h_t(cmX) = \int_a^b \varphi(x - \ell_m) e^{it(x - \ell_m)} e^{-2\pi i c e^x}\, dx$ with
  $\ell_m = \log(mX)$ and an interval $[a, b]$ independent of $m$. Inserting
  $\varphi(v) = \int \hat\varphi(\rho) e^{2\pi i \rho v}\, d\rho$ and exchanging the integrals,
  $$\sum_{1 \le m \le N} \hat h_t(cmX) = \int \hat\varphi(\rho)\, X^{-i\tau}\, J_c(\tau)
  \sum_{1 \le m \le N} m^{-i\tau} \, d\rho, \qquad \tau = t + 2\pi\rho,$$
  where $J_c(\tau) = \int_a^b e^{i(\tau x - 2\pi c e^x)}\, dx$.
* For $|2\pi\rho| \le T^{\delta} \le |t|/2$ van der Corput's tests give
  $|J_c(\tau)| \le 18 |\tau|^{-1/2} \ll |t|^{-1/2}$; the remaining $\rho$ contribute
  $O(T^{-A})$ by the decay of $\hat\varphi(\rho) = \hat h_{-2\pi\rho}(0)$ in $\rho$.

The statement of the paper's lemma used by the rest of the proof, with the error term
$C T^{-100}$ inside the integral as it is parsed in its formal statement, follows from the
version with the error term $C T^{-101}$ outside, since $T^{-101} \le |t|^{-1/2} T^{-100}$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform Real

/-! ### The weight in logarithmic coordinates -/

-- The function `φ(v) = w(e^v)^2 e^v`, so that `w(u)^2 du = φ(log u) d(log u)`.
private def logWeight (v : ℝ) : ℂ :=
  ((weight (Real.exp v) ^ 2 * Real.exp v : ℝ) : ℂ)

private theorem continuous_logWeight : Continuous logWeight := by
  have := contDiff_weight.continuous
  unfold logWeight
  fun_prop

private theorem logWeight_eq_zero {v : ℝ} (hv : v ∉ Set.Icc 0 1) : logWeight v = 0 := by
  have : Real.exp v ∉ Set.Icc 1 2 := by
    rintro ⟨h₁, h₂⟩
    refine hv ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · linarith [Real.exp_lt_exp.mpr h, Real.exp_zero]
    · linarith [Real.exp_lt_exp.mpr h, Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  simp [logWeight, weight_eq_zero_of_notMem this]

private theorem integrable_logWeight : Integrable logWeight :=
  continuous_logWeight.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ hv => logWeight_eq_zero hv)

-- Substituting `u = e^v` in the Fourier integral of `h_t`.
private theorem fourier_hFun_eq_integral (t ξ : ℝ) :
    𝓕 (hFun t) ξ =
      ∫ v, logWeight v * cexp (((t * v - 2 * π * ξ * Real.exp v : ℝ) : ℂ) * I) := by
  rw [Real.fourier_real_eq]
  have hvan : ∀ u ∉ Set.Ioi (0 : ℝ), 𝐞 (-(u * ξ)) • hFun t u = 0 := fun u hu => by
    rw [hFun_eq_zero_of_notMem t fun h => hu (lt_of_lt_of_le one_pos h.1), smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← Real.range_exp, ← Set.image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  congr 1
  funext v
  have hu : (0 : ℝ) < Real.exp v := Real.exp_pos v
  rw [abs_of_pos hu, hFun, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← ofReal_log hu.le,
    Real.log_exp]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.real_smul, logWeight]
  push_cast
  have e : cexp (2 * π * -(cexp v * ξ) * I) * cexp (v * (I * t)) =
      cexp ((t * v - 2 * π * ξ * cexp v) * I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  linear_combination (cexp v * (weight (Real.exp v) : ℂ) ^ 2) * e

/-! ### Fourier inversion of the weight in logarithmic coordinates -/

private theorem fourier_logWeight_eq (ρ : ℝ) : 𝓕 logWeight ρ = 𝓕 (hFun (-(2 * π * ρ))) 0 := by
  rw [fourier_hFun_eq_integral, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext v
  rw [smul_eq_mul, mul_comm]
  congr 3
  push_cast
  ring

private theorem norm_fourier_logWeight_le (ρ : ℝ) : ‖𝓕 logWeight ρ‖ ≤ 1 := by
  rw [fourier_logWeight_eq]
  exact norm_fourier_hFun_le _ _

private theorem fourier_logWeight_decay (k : ℕ) :
    ∃ C : ℝ, ∀ ρ : ℝ, ‖𝓕 logWeight ρ‖ * |ρ| ^ k ≤ C := by
  obtain ⟨C, hC⟩ := fourier_hFun_decay_time k
  refine ⟨C / (2 * π) ^ k, fun ρ => ?_⟩
  have h := hC (-(2 * π * ρ)) 0
  rw [abs_zero, add_zero, one_pow, mul_one, ← fourier_logWeight_eq, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem continuous_fourier_logWeight : Continuous (𝓕 logWeight) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_logWeight

-- The weighted moments `∫ |φ̂(ρ)| |ρ|^k dρ` are finite.
private theorem integrable_fourier_logWeight_mul_pow (k : ℕ) :
    Integrable fun ρ : ℝ => ‖𝓕 logWeight ρ‖ * |ρ| ^ k := by
  obtain ⟨C₁, hC₁⟩ := fourier_logWeight_decay k
  obtain ⟨C₂, hC₂⟩ := fourier_logWeight_decay (k + 2)
  refine (integrable_inv_one_add_sq.const_mul (C₁ + C₂)).mono'
    ((continuous_fourier_logWeight.norm.mul (continuous_abs.pow k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ρ => ?_)
  have hpos : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos]
  have h2 := hC₂ ρ
  rw [pow_add, ← mul_assoc, sq_abs] at h2
  nlinarith [hC₁ ρ]

private theorem integrable_fourier_logWeight : Integrable (𝓕 logWeight) := by
  refine (integrable_fourier_logWeight_mul_pow 0).congr'
    continuous_fourier_logWeight.aestronglyMeasurable (Filter.Eventually.of_forall fun ρ => ?_)
  simp

-- Fourier inversion: `φ(v) = ∫ φ̂(ρ) e^{2π i ρ v} dρ`.
private theorem logWeight_eq_integral (v : ℝ) :
    logWeight v = ∫ ρ, 𝓕 logWeight ρ * cexp (((2 * π * ρ * v : ℝ) : ℂ) * I) := by
  conv_lhs => rw [← continuous_logWeight.fourierInv_fourier_eq integrable_logWeight
    integrable_fourier_logWeight]
  rw [Real.fourierInv_eq']
  congr 1
  funext ρ
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 4
  ring

/-! ### The terms $\hat h_t(c e^{\ell})$ as integrals over the dual variable -/

-- The oscillatory integral `J_c(τ) = ∫_a^b e^{i(τ x - 2π c e^x)} dx`.
private def oscInt (c a b τ : ℝ) : ℂ :=
  ∫ x in a..b, cexp (((τ * x - 2 * π * c * Real.exp x : ℝ) : ℂ) * I)

private theorem continuous_oscInt (c a b : ℝ) : Continuous (oscInt c a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun τ x : ℝ => cexp (((τ * x - 2 * π * c * Real.exp x : ℝ) : ℂ) * I))
    (by fun_prop) a b

private theorem norm_oscInt_le (c τ : ℝ) {a b : ℝ} (hab : a ≤ b) : ‖oscInt c a b τ‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun x => cexp (((τ * x - 2 * π * c * Real.exp x : ℝ) : ℂ) * I))
    (fun x _ => (norm_exp_ofReal_mul_I _).le)
  rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h

-- For `a < ℓ` and `ℓ + 1 ≤ b`, substituting `x = v + ℓ`, inverting `φ` and exchanging the
-- integrals gives `ĥ_t(c e^ℓ) = ∫ φ̂(ρ) e^{-i(t + 2πρ)ℓ} J_c(t + 2πρ) dρ`.
private theorem fourier_hFun_exp_eq (t c ℓ a b : ℝ) (ha : a < ℓ) (hb : ℓ + 1 ≤ b) :
    𝓕 (hFun t) (c * Real.exp ℓ) = ∫ ρ, 𝓕 logWeight ρ *
      cexp (((-((t + 2 * π * ρ) * ℓ) : ℝ) : ℂ) * I) * oscInt c a b (t + 2 * π * ρ) := by
  have hab : a ≤ b := by linarith
  set F : ℝ → ℝ → ℂ := fun x ρ => 𝓕 logWeight ρ * cexp (((-((t + 2 * π * ρ) * ℓ) : ℝ) : ℂ) * I) *
    cexp ((((t + 2 * π * ρ) * x - 2 * π * c * Real.exp x : ℝ) : ℂ) * I) with hF
  rw [fourier_hFun_eq_integral, ← integral_sub_right_eq_self _ ℓ]
  have hvan : ∀ x ∉ Set.Ioc a b, logWeight (x - ℓ) *
      cexp (((t * (x - ℓ) - 2 * π * (c * Real.exp ℓ) * Real.exp (x - ℓ) : ℝ) : ℂ) * I) = 0 := by
    intro x hx
    rw [logWeight_eq_zero, zero_mul]
    rintro ⟨h1, h2⟩
    exact hx ⟨by linarith, by linarith⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
  have hpt : ∀ x, logWeight (x - ℓ) *
      cexp (((t * (x - ℓ) - 2 * π * (c * Real.exp ℓ) * Real.exp (x - ℓ) : ℝ) : ℂ) * I) =
      ∫ ρ, F x ρ := by
    intro x
    rw [logWeight_eq_integral, ← integral_mul_const]
    congr 1
    funext ρ
    have hexp : Real.exp ℓ * Real.exp (x - ℓ) = Real.exp x := by
      rw [← Real.exp_add]
      ring_nf
    have e : cexp (((2 * π * ρ * (x - ℓ) : ℝ) : ℂ) * I) *
        cexp (((t * (x - ℓ) - 2 * π * (c * Real.exp ℓ) * Real.exp (x - ℓ) : ℝ) : ℂ) * I) =
        cexp (((-((t + 2 * π * ρ) * ℓ) : ℝ) : ℂ) * I) *
          cexp ((((t + 2 * π * ρ) * x - 2 * π * c * Real.exp x : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [show t * (x - ℓ) - 2 * π * (c * Real.exp ℓ) * Real.exp (x - ℓ) =
        t * (x - ℓ) - 2 * π * c * (Real.exp ℓ * Real.exp (x - ℓ)) by ring, hexp]
      push_cast
      ring
    simp only [hF]
    rw [mul_assoc (𝓕 logWeight ρ), e]
    ring
  simp_rw [hpt]
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hc := continuous_fourier_logWeight
    refine ((integrable_const (1 : ℝ)).mul_prod integrable_fourier_logWeight.norm).mono'
      (by simp only [hF]; fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, hF, norm_mul, norm_exp_ofReal_mul_I, mul_one, one_mul, le_refl]
  rw [integral_integral_swap hint]
  congr 1
  funext ρ
  simp only [hF]
  rw [integral_const_mul, oscInt, intervalIntegral.integral_of_le hab]

/-! ### Summation over the frequencies -/

-- The Dirichlet polynomial `∑_{1 ≤ m ≤ N} m^{-iτ}`.
private def dirPoly (N : ℕ) (τ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-(I * τ))

private theorem continuous_dirPoly (N : ℕ) : Continuous (dirPoly N) := by
  unfold dirPoly
  refine continuous_finsetSum _ fun m hm => ?_
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hm0)

private theorem norm_dirPoly_le (N : ℕ) (τ : ℝ) : ‖dirPoly N τ‖ ≤ N := by
  unfold dirPoly
  refine (norm_sum_le _ _).trans ?_
  have : ∀ m ∈ Finset.Icc 1 N, ‖(m : ℂ) ^ (-(I * τ))‖ = 1 := fun m hm => by
    rw [norm_natCast_cpow_of_pos (by have := (Finset.mem_Icc.mp hm).1; omega)]
    simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

-- `e^{-iτ(log m + log X)} = e^{-iτ log X} m^{-iτ}`.
private theorem exp_neg_mul_log_eq (τ X : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    cexp (((-(τ * (Real.log m + Real.log X))) : ℝ) * I) =
      cexp (((-(τ * Real.log X)) : ℝ) * I) * (m : ℂ) ^ (-(I * τ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cpow_def_of_ne_zero hm0, ← Complex.natCast_log, ← Complex.exp_add]
  congr 1
  push_cast
  ring

-- The sum over `1 ≤ m ≤ N` of `ĥ_t(c m X)` as one integral over the dual variable.
private theorem sum_fourier_hFun_eq (t c X : ℝ) (N : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 N, 𝓕 (hFun t) (c * m * X) = ∫ ρ, 𝓕 logWeight ρ *
      cexp (((-((t + 2 * π * ρ) * Real.log X)) : ℝ) * I) *
      oscInt c (Real.log X - 1) (Real.log X + N + 1) (t + 2 * π * ρ) *
      dirPoly N (t + 2 * π * ρ) := by
  have hX0 : 0 < X := by linarith
  have hterm : ∀ m ∈ Finset.Icc 1 N, 𝓕 (hFun t) (c * m * X) = ∫ ρ, 𝓕 logWeight ρ *
      cexp (((-((t + 2 * π * ρ) * (Real.log m + Real.log X))) : ℝ) * I) *
      oscInt c (Real.log X - 1) (Real.log X + N + 1) (t + 2 * π * ρ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
    have hlogm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
    rw [show c * m * X = c * Real.exp (Real.log m + Real.log X) by
      rw [Real.exp_add, Real.exp_log hm0, Real.exp_log hX0]; ring]
    exact fourier_hFun_exp_eq t c _ _ _ (by linarith) (by linarith)
  have hint : ∀ m ∈ Finset.Icc 1 N, Integrable fun ρ => 𝓕 logWeight ρ *
      cexp (((-((t + 2 * π * ρ) * (Real.log m + Real.log X))) : ℝ) * I) *
      oscInt c (Real.log X - 1) (Real.log X + N + 1) (t + 2 * π * ρ) := by
    intro m _
    have hosc := continuous_oscInt c (Real.log X - 1) (Real.log X + N + 1)
    refine (integrable_fourier_logWeight.mul_bdd (c := Real.log X + N + 1 - (Real.log X - 1))
      (by fun_prop : Continuous fun ρ : ℝ =>
        cexp (((-((t + 2 * π * ρ) * (Real.log m + Real.log X))) : ℝ) * I) *
          oscInt c (Real.log X - 1) (Real.log X + N + 1) (t + 2 * π * ρ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ρ => ?_)).congr (Filter.Eventually.of_forall fun ρ => ?_)
    · rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact norm_oscInt_le _ _ (by linarith)
    · simp only
      ring
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ hint]
  congr 1
  funext ρ
  rw [dirPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [exp_neg_mul_log_eq _ _ (Finset.mem_Icc.mp hm).1]
  ring

/-! ### Bounding the sum over the frequencies -/

-- The moment `∫ |φ̂(ρ)| |ρ|^k dρ`.
private def logWeightMoment (k : ℕ) : ℝ :=
  ∫ ρ, ‖𝓕 logWeight ρ‖ * |ρ| ^ k

private theorem logWeightMoment_nonneg (k : ℕ) : 0 ≤ logWeightMoment k :=
  integral_nonneg fun _ => by positivity

-- For `|ρ| ≤ R` the van der Corput bound for `J_c(t + 2πρ)` applies; for `|ρ| > R` the decay of
-- `φ̂` makes the contribution small.
private theorem norm_sum_fourier_hFun_le {c t X R : ℝ} (N k : ℕ) (hc : c = 1 ∨ c = -1)
    (hX : 1 ≤ X) (ht : 2 ≤ |t|) (hR : 0 < R) (hRt : 2 * π * R ≤ |t| / 2) :
    ‖∑ m ∈ Finset.Icc 1 N, 𝓕 (hFun t) (c * m * X)‖ ≤
      18 * Real.sqrt 2 / Real.sqrt |t| * (∫ ρ in (-R)..R, ‖dirPoly N (t + 2 * π * ρ)‖) +
      ((N : ℝ) + 2) * N / R ^ k * logWeightMoment k := by
  set A := 18 * Real.sqrt 2 / Real.sqrt |t| with hAdef
  set B := ((N : ℝ) + 2) * N / R ^ k with hBdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hDc := continuous_dirPoly N
  have hGi1 : Integrable
      ((Set.Icc (-R) R).indicator fun ρ => A * ‖dirPoly N (t + 2 * π * ρ)‖) :=
    (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  have hGi2 : Integrable fun ρ => B * (‖𝓕 logWeight ρ‖ * |ρ| ^ k) :=
    (integrable_fourier_logWeight_mul_pow k).const_mul B
  have hGint : ∫ ρ, ((Set.Icc (-R) R).indicator (fun ρ => A * ‖dirPoly N (t + 2 * π * ρ)‖) ρ +
      B * (‖𝓕 logWeight ρ‖ * |ρ| ^ k)) =
      A * (∫ ρ in (-R)..R, ‖dirPoly N (t + 2 * π * ρ)‖) + B * logWeightMoment k := by
    have h1 : ∫ ρ, (Set.Icc (-R) R).indicator (fun ρ => A * ‖dirPoly N (t + 2 * π * ρ)‖) ρ =
        A * ∫ ρ in (-R)..R, ‖dirPoly N (t + 2 * π * ρ)‖ := by
      rw [integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
    have h2 : ∫ ρ, B * (‖𝓕 logWeight ρ‖ * |ρ| ^ k) = B * logWeightMoment k := by
      rw [integral_const_mul, logWeightMoment]
    rw [integral_add hGi1 hGi2, h1, h2]
  rw [sum_fourier_hFun_eq t c X N hX, ← hGint]
  refine norm_integral_le_of_norm_le (hGi1.add hGi2) (Filter.Eventually.of_forall fun ρ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hφ1 := norm_fourier_logWeight_le ρ
  have hφ0 := norm_nonneg (𝓕 logWeight ρ)
  have hD0 := norm_nonneg (dirPoly N (t + 2 * π * ρ))
  have hDN := norm_dirPoly_le N (t + 2 * π * ρ)
  have hab : Real.log X - 1 ≤ Real.log X + N + 1 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  set J := oscInt c (Real.log X - 1) (Real.log X + N + 1) (t + 2 * π * ρ)
  have hJ0 := norm_nonneg J
  by_cases hρ : ρ ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hρ]
    have hτ : |t| / 2 ≤ |t + 2 * π * ρ| := by
      have h1 : |2 * π * ρ| ≤ 2 * π * R := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        gcongr
        exact abs_le.mpr hρ
      have h2 := abs_sub_abs_le_abs_sub t (-(2 * π * ρ))
      rw [abs_neg, sub_neg_eq_add] at h2
      linarith
    have hτ1 : 1 ≤ |t + 2 * π * ρ| := by linarith
    have hJ : ‖J‖ ≤ A := by
      refine (norm_integral_exp_phase_le hc hτ1 hab).trans ?_
      have hs : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr (by linarith)
      have h2 : 0 < Real.sqrt 2 := by positivity
      calc 18 / Real.sqrt |t + 2 * π * ρ| ≤ 18 / Real.sqrt (|t| / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
              (Real.sqrt_le_sqrt hτ)
        _ = A := by
            rw [hAdef, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
    have hB0 : 0 ≤ B * (‖𝓕 logWeight ρ‖ * |ρ| ^ k) := by positivity
    calc ‖𝓕 logWeight ρ‖ * ‖J‖ * ‖dirPoly N (t + 2 * π * ρ)‖
        ≤ 1 * A * ‖dirPoly N (t + 2 * π * ρ)‖ := by gcongr
      _ ≤ A * ‖dirPoly N (t + 2 * π * ρ)‖ + B * (‖𝓕 logWeight ρ‖ * |ρ| ^ k) := by linarith
  · rw [Set.indicator_of_notMem hρ, zero_add]
    have hρR : R < |ρ| := by
      by_contra h
      exact hρ (abs_le.mp (not_lt.mp h))
    have hJ : ‖J‖ ≤ N + 2 := by
      have := norm_oscInt_le c (t + 2 * π * ρ) hab
      linarith
    have hpow : 1 ≤ |ρ| ^ k / R ^ k := by
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hR.le hρR.le k
    calc ‖𝓕 logWeight ρ‖ * ‖J‖ * ‖dirPoly N (t + 2 * π * ρ)‖
        ≤ (‖𝓕 logWeight ρ‖ * (|ρ| ^ k / R ^ k)) * (N + 2) * N := by
          gcongr
          exact le_mul_of_one_le_right hφ0 hpow
      _ = B * (‖𝓕 logWeight ρ‖ * |ρ| ^ k) := by
          rw [hBdef]
          field_simp

-- The substitution `u = 2πρ`.
private theorem integral_dirPoly_comp_mul (N : ℕ) (t R : ℝ) :
    ∫ ρ in (-R)..R, ‖dirPoly N (t + 2 * π * ρ)‖ =
      (2 * π)⁻¹ * ∫ u in (-(2 * π * R))..(2 * π * R), ‖dirPoly N (t + u)‖ := by
  have h := intervalIntegral.integral_comp_mul_left (a := -R) (b := R)
    (fun u => ‖dirPoly N (t + u)‖) (by positivity : (2 * π : ℝ) ≠ 0)
  rw [mul_neg, smul_eq_mul] at h
  exact h

/-! ### The tails of the frequency sums -/

private theorem decay_const_nonneg {K : ℝ} {j : ℕ}
    (hK : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ j ≤ K * (1 + |t|) ^ j) : 0 ≤ K := by
  have h := hK 0 1
  rw [abs_zero, add_zero, one_pow, mul_one, abs_one, one_pow, mul_one] at h
  exact (norm_nonneg _).trans h

private theorem norm_fourier_hFun_le_of_decay {K : ℝ} {j : ℕ}
    (hK : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ j ≤ K * (1 + |t|) ^ j) (t : ℝ) {ξ : ℝ}
    (hξ : ξ ≠ 0) : ‖𝓕 (hFun t) ξ‖ ≤ K * (1 + |t|) ^ j / |ξ| ^ j := by
  rw [le_div_iff₀ (by positivity)]
  exact hK t ξ

-- A sequence bounded by `B / (n + 1)^2` is summable with sum at most `2B`.
private theorem summable_and_norm_tsum_le {g : ℕ → ℂ} {B : ℝ}
    (h : ∀ n : ℕ, ‖g n‖ ≤ B / ((n : ℝ) + 1) ^ 2) : Summable g ∧ ‖∑' n, g n‖ ≤ 2 * B := by
  have hs : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (h 0)
    simpa using this
  have hs' : HasSum (fun n : ℕ => B / ((n : ℝ) + 1) ^ 2) (B * (π ^ 2 / 6)) := by
    have := hs.mul_left B
    simpa [div_eq_mul_one_div B] using this
  refine ⟨Summable.of_norm_bounded hs'.summable h, (tsum_of_norm_bounded hs' h).trans ?_⟩
  have hπ : π ^ 2 / 6 ≤ 2 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  nlinarith

-- Splitting the sum over `m ≠ 0` into positive and negative `m`.
private theorem tsum_ne_zero_eq (f : ℤ → ℂ) (h₁ : Summable fun n : ℕ => f ((n : ℤ) + 1))
    (h₂ : Summable fun n : ℕ => f (-((n : ℤ) + 1))) :
    ∑' m : {m : ℤ // m ≠ 0}, f m = ∑' n : ℕ, f ((n : ℤ) + 1) + ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
  have h₀ : Summable fun n : ℕ => f n :=
    (summable_nat_add_iff 1).mp (by simpa using h₁)
  have hf : Summable f := Summable.of_nat_of_neg_add_one h₀ h₂
  have e1 : ∑' m, f m = f 0 + ∑' m : {m : ℤ // m ≠ 0}, f m := by
    rw [← hf.tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton]
    rfl
  have e2 := tsum_of_nat_of_neg_add_one h₀ h₂
  rw [h₀.tsum_eq_zero_add] at e2
  push_cast at e2
  rw [e1] at e2
  linear_combination e2

-- Crude bound for the positive or negative frequencies, from the decay of order `2`.
private theorem norm_tsum_half_le_crude {c t X K : ℝ}
    (hK : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ 2 ≤ K * (1 + |t|) ^ 2) (hc : c = 1 ∨ c = -1)
    (hX : 1 ≤ X) :
    Summable (fun n : ℕ => 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X)) ∧
      ‖∑' n : ℕ, 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X)‖ ≤ 2 * (K * (1 + |t|) ^ 2) := by
  have hK0 := decay_const_nonneg hK
  have hc1 : |c| = 1 := by rcases hc with rfl | rfl <;> simp
  refine summable_and_norm_tsum_le fun n => ?_
  have hξ : |c * ((n : ℝ) + 1) * X| = ((n : ℝ) + 1) * X := by
    rw [abs_mul, abs_mul, hc1, one_mul, abs_of_pos (by positivity), abs_of_pos (by linarith)]
  have hξ0 : c * ((n : ℝ) + 1) * X ≠ 0 := by
    rw [← abs_ne_zero, hξ]
    have : (0 : ℝ) < X := by linarith
    positivity
  refine (norm_fourier_hFun_le_of_decay hK t hξ0).trans ?_
  rw [hξ]
  gcongr
  exact le_mul_of_one_le_right (by positivity) hX

-- The positive or negative frequencies: the terms with `|m| ≤ N = ⌊M⌋` and the tail.
private theorem norm_tsum_half_le {c t X M R : ℝ} {N k j : ℕ} {Kj : ℝ}
    (hKj : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ (j + 2) ≤ Kj * (1 + |t|) ^ (j + 2))
    (hsum : Summable fun n : ℕ => 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X))
    (hc : c = 1 ∨ c = -1) (hX : 1 ≤ X) (ht : 2 ≤ |t|) (hR : 0 < R)
    (hRt : 2 * π * R ≤ |t| / 2) (hM : 0 < M) (hN : N = ⌊M⌋₊) :
    ‖∑' n : ℕ, 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X)‖ ≤
      18 * Real.sqrt 2 / Real.sqrt |t| *
        ((2 * π)⁻¹ * ∫ u in (-(2 * π * R))..(2 * π * R), ‖dirPoly N (t + u)‖) +
      ((N : ℝ) + 2) * N / R ^ k * logWeightMoment k +
      2 * (Kj * (1 + |t|) ^ (j + 2) / (M * X) ^ j) := by
  have hKj0 := decay_const_nonneg hKj
  have hc1 : |c| = 1 := by rcases hc with rfl | rfl <;> simp
  have hX0 : (0 : ℝ) < X := by linarith
  set g : ℕ → ℂ := fun n => 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X) with hg
  -- the tail
  have htail : ∀ i : ℕ,
      ‖g (i + N)‖ ≤ Kj * (1 + |t|) ^ (j + 2) / (M * X) ^ j / ((i : ℝ) + 1) ^ 2 := by
    intro i
    have hξ : |c * (((i + N : ℕ) : ℝ) + 1) * X| = ((i : ℝ) + N + 1) * X := by
      rw [abs_mul, abs_mul, hc1, one_mul, abs_of_pos (by positivity), abs_of_pos hX0]
      push_cast
      ring
    have hξ0 : c * (((i + N : ℕ) : ℝ) + 1) * X ≠ 0 := by
      rw [← abs_ne_zero, hξ]
      positivity
    refine (norm_fourier_hFun_le_of_decay hKj t hξ0).trans ?_
    rw [hξ, div_div]
    have hMN : M < N + 1 := by
      rw [hN]
      exact Nat.lt_floor_add_one M
    have h1 : M * X ≤ ((i : ℝ) + N + 1) * X := by
      gcongr
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h2 : (i : ℝ) + 1 ≤ ((i : ℝ) + N + 1) * X := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    gcongr
    rw [pow_add]
    gcongr
  obtain ⟨-, htail'⟩ := summable_and_norm_tsum_le htail
  -- the terms with `|m| ≤ N`
  have hmain : ∑ i ∈ Finset.range N, g i = ∑ m ∈ Finset.Icc 1 N, 𝓕 (hFun t) (c * m * X) := by
    rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc]
    have := Finset.sum_Ico_add' (fun m : ℕ => 𝓕 (hFun t) (c * m * X)) 0 N 1
    rw [zero_add] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg]
    push_cast
    rfl
  have hmain' := norm_sum_fourier_hFun_le (c := c) (t := t) (X := X) N k hc hX ht hR hRt
  rw [integral_dirPoly_comp_mul] at hmain'
  rw [← hsum.sum_add_tsum_nat_add N, hmain]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ### Numerical estimates for the error terms -/

private theorem error_main_le {T M δ A R : ℝ} {k : ℕ} (hT : 1 ≤ T) (hM0 : 0 ≤ M)
    (hM2 : M ≤ T ^ 2) (hR : R = T ^ δ / (2 * π)) (hk : A + 4 ≤ δ * k) :
    ((⌊M⌋₊ : ℝ) + 2) * ⌊M⌋₊ / R ^ k ≤ 3 * (2 * π) ^ k * T ^ (-A) := by
  have hT0 : 0 < T := by linarith
  set N := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hM0
  have hN2 : ((N : ℝ) + 2) * N ≤ 3 * T ^ 4 := by
    have h1 : ((N : ℝ) + 2) * N ≤ 3 * (N : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    have h2 : (N : ℝ) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr; exact hNM.trans hM2
    calc ((N : ℝ) + 2) * N ≤ 3 * (N : ℝ) ^ 2 := h1
      _ ≤ 3 * (T ^ 2) ^ 2 := by gcongr
      _ = 3 * T ^ 4 := by ring
  have hRk : R ^ k = T ^ (δ * k) / (2 * π) ^ k := by
    rw [hR, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  have hTk : T ^ (4 : ℕ) / T ^ (δ * k) ≤ T ^ (-A) := by
    rw [← Real.rpow_natCast T 4, ← Real.rpow_sub hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have hpos : 0 < T ^ (δ * k) := Real.rpow_pos_of_pos hT0 _
  rw [hRk, div_div_eq_mul_div]
  calc ((N : ℝ) + 2) * N * (2 * π) ^ k / T ^ (δ * k)
      ≤ 3 * T ^ 4 * (2 * π) ^ k / T ^ (δ * k) := by gcongr
    _ = 3 * (2 * π) ^ k * (T ^ (4 : ℕ) / T ^ (δ * k)) := by ring
    _ ≤ 3 * (2 * π) ^ k * T ^ (-A) := by gcongr

private theorem error_tail_le {T t M X η A Kj : ℝ} {j : ℕ} (hT : 1 ≤ T) (ht1 : 1 ≤ |t|)
    (htT : |t| ≤ T) (hKj : 0 ≤ Kj) (hMX : T ^ η * |t| ≤ M * X)
    (hj : A + 2 ≤ η * j) :
    Kj * (1 + |t|) ^ (j + 2) / (M * X) ^ j ≤ 2 ^ (j + 2) * Kj * T ^ (-A) := by
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < |t| := by linarith
  have hTη : 0 < T ^ η := Real.rpow_pos_of_pos hT0 η
  have h1 : (1 + |t|) ^ (j + 2) ≤ 2 ^ (j + 2) * |t| ^ (j + 2) := by
    rw [← mul_pow]
    gcongr
    linarith
  have h2 : (T ^ η * |t|) ^ j ≤ (M * X) ^ j := by gcongr
  have hpos : 0 < (T ^ η * |t|) ^ j := by positivity
  have hTj : (T ^ η) ^ j = T ^ (η * j) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  have h3 : T ^ (2 : ℕ) / T ^ (η * j) ≤ T ^ (-A) := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_sub hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have hpos' : 0 < T ^ (η * j) := Real.rpow_pos_of_pos hT0 _
  calc Kj * (1 + |t|) ^ (j + 2) / (M * X) ^ j
      ≤ Kj * (2 ^ (j + 2) * |t| ^ (j + 2)) / (T ^ η * |t|) ^ j := by gcongr
    _ = 2 ^ (j + 2) * Kj * (|t| ^ 2 / T ^ (η * j)) := by
        rw [mul_pow, hTj, pow_add]
        field_simp
        ring
    _ ≤ 2 ^ (j + 2) * Kj * (T ^ (2 : ℕ) / T ^ (η * j)) := by gcongr
    _ ≤ 2 ^ (j + 2) * Kj * T ^ (-A) := by gcongr

private theorem coeff_le (t : ℝ) (ht : 0 < |t|) :
    18 * Real.sqrt 2 / Real.sqrt |t| * (2 * π)⁻¹ ≤ 5 * |t| ^ (-(1 : ℝ) / 2) := by
  have hs : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr ht
  rw [neg_div, Real.rpow_neg (abs_nonneg t), ← Real.sqrt_eq_rpow]
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hπ := Real.pi_gt_three
  have hc : 18 * Real.sqrt 2 / (2 * π) ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc 18 * Real.sqrt 2 / Real.sqrt |t| * (2 * π)⁻¹ =
        18 * Real.sqrt 2 / (2 * π) * (Real.sqrt |t|)⁻¹ := by ring
    _ ≤ 5 * (Real.sqrt |t|)⁻¹ := by gcongr

/-! ### The approximate functional equation -/

-- The positive or negative frequencies, for `T` large in terms of `ε`.
private theorem norm_tsum_half_le_large {c t X T M η A δ : ℝ} {k j : ℕ} {Kj : ℝ}
    (hKj : ∀ t ξ : ℝ, ‖𝓕 (hFun t) ξ‖ * |ξ| ^ (j + 2) ≤ Kj * (1 + |t|) ^ (j + 2))
    (hsum : Summable fun n : ℕ => 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X))
    (hc : c = 1 ∨ c = -1) (hX : 1 ≤ X) (hT : 1 ≤ T) (htT : |t| ≤ T) (hδ : 0 < δ)
    (hδη : δ ≤ η) (hTδ : 2 * T ^ δ ≤ |t|) (hMlow : T ^ η * |t| / X ≤ M) (hM2 : M ≤ T ^ 2)
    (hk : A + 4 ≤ δ * k) (hj : A + 2 ≤ η * j) :
    ‖∑' n : ℕ, 𝓕 (hFun t) (c * ((n : ℝ) + 1) * X)‖ ≤
      5 * |t| ^ (-(1 : ℝ) / 2) *
        (∫ u in (-T ^ η)..(T ^ η), ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖) +
      (3 * (2 * π) ^ k * logWeightMoment k + 2 * (2 ^ (j + 2) * Kj)) * T ^ (-A) := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hTδ1 : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
  have hTδη : T ^ δ ≤ T ^ η := Real.rpow_le_rpow_of_exponent_le hT hδη
  have ht2 : 2 ≤ |t| := by linarith
  set R := T ^ δ / (2 * π) with hRdef
  have h2πR : 2 * π * R = T ^ δ := by rw [hRdef]; field_simp
  have hR : 0 < R := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMlow
  have hMX : T ^ η * |t| ≤ M * X := by rwa [div_le_iff₀ hX0] at hMlow
  have hKj0 := decay_const_nonneg hKj
  have h := norm_tsum_half_le (k := k) hKj hsum hc hX ht2 hR (by rw [h2πR]; linarith) hMpos rfl
  rw [h2πR] at h
  have hDc := continuous_dirPoly ⌊M⌋₊
  have hI : ∫ u in (-T ^ δ)..(T ^ δ), ‖dirPoly ⌊M⌋₊ (t + u)‖ ≤
      ∫ u in (-T ^ η)..(T ^ η), ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ := by
    have he : (fun u : ℝ => ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖) =
        fun u => ‖dirPoly ⌊M⌋₊ (t + u)‖ := by
      funext u
      simp [dirPoly]
    rw [he]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hTδη
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((by fun_prop : Continuous fun u => ‖dirPoly ⌊M⌋₊ (t + u)‖).intervalIntegrable _ _)
  have hI0 : 0 ≤ ∫ u in (-T ^ δ)..(T ^ δ), ‖dirPoly ⌊M⌋₊ (t + u)‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have hcoef := coeff_le t (by linarith)
  have e1 : 18 * Real.sqrt 2 / Real.sqrt |t| *
      ((2 * π)⁻¹ * ∫ u in (-T ^ δ)..(T ^ δ), ‖dirPoly ⌊M⌋₊ (t + u)‖) ≤
      5 * |t| ^ (-(1 : ℝ) / 2) *
        (∫ u in (-T ^ η)..(T ^ η), ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖) := by
    rw [← mul_assoc]
    exact mul_le_mul hcoef hI hI0 (by positivity)
  have e2 := error_main_le (k := k) hT hMpos.le hM2 hRdef hk
  have e3 := error_tail_le (j := j) hT (by linarith) htT hKj0 hMX hj
  have hL := logWeightMoment_nonneg k
  have e2' := mul_le_mul_of_nonneg_right e2 hL
  nlinarith

/-- **Approximate functional equation, with the error term outside the integral.** For all
$\varepsilon, \eta > 0$ and $A \ge 0$ there is $C \ge 0$ such that for reals $X, T, t, M$ with
$1 \le X \le T$, $T^{\varepsilon} \le |t| \le T$ and $T^{\eta} |t| / X \le M \le T^2$,
$$\Bigl|\sum_{m \ne 0} \hat h_t(mX)\Bigr| \le C |t|^{-1/2}
\int_{-T^{\eta}}^{T^{\eta}} \Bigl|\sum_{1 \le m \le M} m^{-i(t + u)}\Bigr| \, du
+ C T^{-A}.$$ -/
public theorem norm_tsum_fourier_hFun_ne_zero_le_integral (ε η A : ℝ) (hε : 0 < ε)
    (hη : 0 < η) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X T t M : ℝ),
      1 ≤ X → X ≤ T → T ^ ε ≤ |t| → |t| ≤ T → T ^ η * |t| / X ≤ M → M ≤ T ^ 2 →
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * X)‖ ≤
        C * |t| ^ (-(1 : ℝ) / 2) * (∫ u in (-T ^ η)..(T ^ η),
          ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖) + C * T ^ (-A) := by
  set δ := min η (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min hη (by linarith)
  set k := ⌈(A + 4) / δ⌉₊
  set j := ⌈(A + 2) / η⌉₊
  have hk : A + 4 ≤ δ * k := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact Nat.le_ceil _
  have hj : A + 2 ≤ η * j := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact Nat.le_ceil _
  obtain ⟨K₂, hK₂⟩ := fourier_hFun_decay_freq 2
  obtain ⟨Kj, hKj⟩ := fourier_hFun_decay_freq (j + 2)
  have hK₂0 := decay_const_nonneg hK₂
  have hKj0 := decay_const_nonneg hKj
  have hL := logWeightMoment_nonneg k
  set T₁ : ℝ := 2 ^ (2 / ε)
  have hT₁ : 1 ≤ T₁ := Real.one_le_rpow (by norm_num) (by positivity)
  set E := 3 * (2 * π) ^ k * logWeightMoment k + 2 * (2 ^ (j + 2) * Kj)
  have hE : 0 ≤ E := by positivity
  set S := 4 * (K₂ * (1 + T₁) ^ 2) * T₁ ^ A
  have hS : 0 ≤ S := by positivity
  refine ⟨10 + 2 * E + S, by positivity, fun X T t M hX hXT htε htT hMlow hM2 => ?_⟩
  have hT : 1 ≤ T := hX.trans hXT
  have hT0 : 0 < T := by linarith
  have ht1 : 1 ≤ |t| := (Real.one_le_rpow hT hε.le).trans htε
  set f : ℤ → ℂ := fun m => 𝓕 (hFun t) (m * X) with hf
  have ep : (fun n : ℕ => f ((n : ℤ) + 1)) = fun n : ℕ => 𝓕 (hFun t) (1 * ((n : ℝ) + 1) * X) := by
    funext n
    simp only [hf]
    push_cast
    ring_nf
  have en : (fun n : ℕ => f (-((n : ℤ) + 1))) =
      fun n : ℕ => 𝓕 (hFun t) (-1 * ((n : ℝ) + 1) * X) := by
    funext n
    simp only [hf]
    push_cast
    ring_nf
  obtain ⟨hs₁, hb₁⟩ := norm_tsum_half_le_crude (t := t) hK₂ (Or.inl rfl) hX
  obtain ⟨hs₂, hb₂⟩ := norm_tsum_half_le_crude (t := t) hK₂ (Or.inr rfl) hX
  have hsplit : ∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * X) =
      ∑' n : ℕ, 𝓕 (hFun t) (1 * ((n : ℝ) + 1) * X) +
        ∑' n : ℕ, 𝓕 (hFun t) (-1 * ((n : ℝ) + 1) * X) := by
    have := tsum_ne_zero_eq f (by rw [ep]; exact hs₁) (by rw [en]; exact hs₂)
    rw [ep, en] at this
    exact this
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  set Iη := ∫ u in (-T ^ η)..(T ^ η), ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖
  have hIη : 0 ≤ Iη := intervalIntegral.integral_nonneg
    (by linarith [Real.rpow_pos_of_pos hT0 η]) fun _ _ => norm_nonneg _
  have htpow : 0 ≤ |t| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg t) _
  have hTA : 0 ≤ T ^ (-A) := Real.rpow_nonneg hT0.le _
  rcases le_or_gt 2 (T ^ (ε / 2)) with hlarge | hsmall
  · -- large `T`
    have hTδ : 2 * T ^ δ ≤ |t| := by
      have h1 : T ^ δ ≤ T ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hT (min_le_right _ _)
      have h2 : T ^ ε = T ^ (ε / 2) * T ^ (ε / 2) := by
        rw [← Real.rpow_add hT0]
        ring_nf
      nlinarith [Real.rpow_pos_of_pos hT0 (ε / 2)]
    have h₁ := norm_tsum_half_le_large hKj hs₁ (Or.inl rfl) hX hT htT hδ (min_le_left _ _)
      hTδ hMlow hM2 hk hj
    have h₂ := norm_tsum_half_le_large hKj hs₂ (Or.inr rfl) hX hT htT hδ (min_le_left _ _)
      hTδ hMlow hM2 hk hj
    have : 0 ≤ |t| ^ (-(1 : ℝ) / 2) * Iη := mul_nonneg htpow hIη
    nlinarith [mul_nonneg hS hTA]
  · -- small `T`: everything is bounded
    have hTT₁ : T ≤ T₁ := by
      have h1 : T = (T ^ (ε / 2)) ^ (2 / ε) := by
        rw [← Real.rpow_mul hT0.le]
        field_simp
        simp
      rw [h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hT0.le _) hsmall.le (by positivity)
    have hb : ‖∑' n : ℕ, 𝓕 (hFun t) (1 * ((n : ℝ) + 1) * X)‖ +
        ‖∑' n : ℕ, 𝓕 (hFun t) (-1 * ((n : ℝ) + 1) * X)‖ ≤ 4 * (K₂ * (1 + T₁) ^ 2) := by
      have : (1 + |t|) ^ 2 ≤ (1 + T₁) ^ 2 := by gcongr; linarith
      nlinarith
    have hT₁A : 4 * (K₂ * (1 + T₁) ^ 2) ≤ S * T ^ (-A) := by
      have h1 : T₁ ^ A * T ^ (-A) ≥ 1 := by
        rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, ge_iff_le, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hT0.le hTT₁ hA
      have h0 : 0 ≤ 4 * (K₂ * (1 + T₁) ^ 2) := by positivity
      calc 4 * (K₂ * (1 + T₁) ^ 2) ≤ 4 * (K₂ * (1 + T₁) ^ 2) * (T₁ ^ A * T ^ (-A)) :=
            le_mul_of_one_le_right h0 h1
        _ = S * T ^ (-A) := by ring
    have : 0 ≤ |t| ^ (-(1 : ℝ) / 2) * Iη := mul_nonneg htpow hIη
    nlinarith [mul_nonneg hE hTA]

/-- **Approximate functional equation.** Lemma 6.2 of Guth and Maynard in the following form,
with a real scale $X$ in place of $N$, a cutoff $M$ chosen freely with
$T^{\eta} |t| / X \le M \le T^2$, and the error term inside the integral. For all
$\varepsilon, \eta > 0$ there is $C$ such that for reals $X, T, t, M$ with $1 \le X \le T$,
$T^{\varepsilon} \le |t| \le T$ and $T^{\eta} |t| / X \le M \le T^2$,
$$\Bigl|\sum_{m \ne 0} \hat h_t(mX)\Bigr| \le C |t|^{-1/2}
\int_{-T^{\eta}}^{T^{\eta}} \Bigl(\Bigl|\sum_{1 \le m \le M} m^{-i(t + u)}\Bigr|
+ C T^{-100}\Bigr) \, du.$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 6.2)][guth2024largevalues]. -/
public theorem approxFunctionalEquation : ApproxFunctionalEquation := by
  intro ε hε η hη
  obtain ⟨C, hC0, hC⟩ := norm_tsum_fourier_hFun_ne_zero_le_integral ε η 101 hε hη (by norm_num)
  refine ⟨max C 1, fun X T t M hX hXT htε htT hMlow hM2 => ?_⟩
  set C' := max C 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hCC' : C ≤ C' := le_max_left _ _
  have hT : 1 ≤ T := hX.trans hXT
  have hT0 : 0 < T := by linarith
  have ht1 : 1 ≤ |t| := (Real.one_le_rpow hT hε.le).trans htε
  have ht0 : 0 < |t| := by linarith
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have h := hC X T t M hX hXT htε htT hMlow hM2
  set D : ℝ → ℝ := fun u => ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ with hD
  have hDc : Continuous D := by
    have := continuous_dirPoly ⌊M⌋₊
    have e : D = fun u => ‖dirPoly ⌊M⌋₊ (t + u)‖ := by
      funext u
      simp [hD, dirPoly]
    rw [e]
    fun_prop
  have hint : ∫ u in (-T ^ η)..(T ^ η), (D u + C' * T ^ (-100 : ℝ)) =
      (∫ u in (-T ^ η)..(T ^ η), D u) + 2 * T ^ η * (C' * T ^ (-100 : ℝ)) := by
    rw [intervalIntegral.integral_add (hDc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  change _ ≤ C' * |t| ^ (-(1 : ℝ) / 2) * ∫ u in (-T ^ η)..(T ^ η), (D u + C' * T ^ (-100 : ℝ))
  rw [hint]
  have hI0 : 0 ≤ ∫ u in (-T ^ η)..(T ^ η), D u :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have htpow : 0 ≤ |t| ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg t) _
  -- `T^{-101} ≤ |t|^{-1/2} T^{-100}`
  have hkey : T ^ (-(101 : ℝ)) ≤ |t| ^ (-(1 : ℝ) / 2) * T ^ (-100 : ℝ) := by
    have h1 : T ^ (-(1 : ℝ) / 2) ≤ |t| ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht0 htT (by norm_num)
    have h2 : T ^ (-(101 : ℝ)) ≤ T ^ (-(1 : ℝ) / 2) * T ^ (-100 : ℝ) := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT0.le _))
  have hT100 : 0 ≤ T ^ (-100 : ℝ) := Real.rpow_nonneg hT0.le _
  have hT101 : 0 ≤ T ^ (-(101 : ℝ)) := Real.rpow_nonneg hT0.le _
  have e1 : C * |t| ^ (-(1 : ℝ) / 2) * ∫ u in (-T ^ η)..(T ^ η), D u ≤
      C' * |t| ^ (-(1 : ℝ) / 2) * ∫ u in (-T ^ η)..(T ^ η), D u := by gcongr
  have e2 : C * T ^ (-(101 : ℝ)) ≤
      C' * |t| ^ (-(1 : ℝ) / 2) * (2 * T ^ η * (C' * T ^ (-100 : ℝ))) := by
    calc C * T ^ (-(101 : ℝ)) ≤ C' * (|t| ^ (-(1 : ℝ) / 2) * T ^ (-100 : ℝ)) :=
          mul_le_mul hCC' hkey hT101 (by linarith)
      _ ≤ C' * (|t| ^ (-(1 : ℝ) / 2) * T ^ (-100 : ℝ)) * (2 * T ^ η * C') := by
          refine le_mul_of_one_le_right (by positivity) ?_
          nlinarith
      _ = C' * |t| ^ (-(1 : ℝ) / 2) * (2 * T ^ η * (C' * T ^ (-100 : ℝ))) := by ring
  have h' : ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * X)‖ ≤
      C * |t| ^ (-(1 : ℝ) / 2) * (∫ u in (-T ^ η)..(T ^ η), D u) + C * T ^ (-(101 : ℝ)) := h
  linarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

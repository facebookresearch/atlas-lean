/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.Inversion

/-!
# Local averages of exponential sums

Let $F(y) = \sum_k a_k e^{i \lambda_k y}$ be a finite exponential sum whose frequencies
$\lambda_k$ lie in an interval $[\Lambda_0, \Lambda_0 + \Lambda]$ of length $\Lambda > 0$. Then
$|F|$ is essentially constant at scale $1/\Lambda$: for every $j$,
$$|F(x)| \le A_j \Lambda \int_{x - w}^{x + w} |F(y)|\, dy
  + B_j (\Lambda w)^{-j} \sum_k |a_k| \qquad (w > 0),$$
with constants depending only on $j$. This is the common core of the local average bounds for
Dirichlet polynomials and for the exponential sum $R$ in
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemmas 11.3 and 11.7)][guth2024largevalues].

The proof follows the paper. Let $\kappa$ be the inverse Fourier transform of $w^2$, where $w$ is
the smooth weight on $[1, 2]$; then $\hat\kappa = 1$ on $[6/5, 9/5]$ by Fourier inversion, and
$\kappa$ decays faster than any power. Writing $1 = \hat\kappa(u_k)$ with
$u_k = 6/5 + \frac{3}{5}(\lambda_k - \Lambda_0)/\Lambda$ gives the reproducing identity
$F(x) = \int \kappa(\xi)\, e(\xi)\, F(x - \tfrac{6\pi}{5\Lambda}\xi)\, d\xi$ with a phase
$|e(\xi)| = 1$; the part $|\xi| \le R$ gives the local average and the rest is bounded with the
decay of $\kappa$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform Real

-- `h_0` is the square of the weight.
private theorem hFun_zero_apply (u : ℝ) : hFun 0 u = ((weight u ^ 2 : ℝ) : ℂ) := by
  simp [hFun]

private theorem hasCompactSupport_hFun_zero : HasCompactSupport (hFun 0) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (tsupport_hFun_subset 0)

private theorem integrable_hFun_zero : Integrable (hFun 0) :=
  (contDiff_hFun 0).continuous.integrable_of_hasCompactSupport hasCompactSupport_hFun_zero

private theorem continuous_fourier_hFun_zero : Continuous (𝓕 (hFun 0)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_hFun_zero

-- Rapid decay of `ĥ_0` in the form `(1 + |ξ|)^j |ĥ_0(ξ)| ≤ K`.
private theorem fourier_hFun_zero_decay (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ j * ‖𝓕 (hFun 0) ξ‖ ≤ K := by
  obtain ⟨C, hC⟩ := fourier_hFun_decay_freq j
  refine ⟨2 ^ j * max 1 C, by positivity, fun ξ => ?_⟩
  have h1 := norm_fourier_hFun_le 0 ξ
  have h2 := hC 0 ξ
  rw [abs_zero, add_zero, one_pow, mul_one] at h2
  have h0 : 0 ≤ ‖𝓕 (hFun 0) ξ‖ := norm_nonneg _
  rcases le_or_gt |ξ| 1 with hξ | hξ
  · calc (1 + |ξ|) ^ j * ‖𝓕 (hFun 0) ξ‖ ≤ 2 ^ j * 1 := by
          gcongr
          · linarith
    _ ≤ 2 ^ j * max 1 C := by gcongr; exact le_max_left _ _
  · calc (1 + |ξ|) ^ j * ‖𝓕 (hFun 0) ξ‖ ≤ (2 * |ξ|) ^ j * ‖𝓕 (hFun 0) ξ‖ := by
          gcongr
          linarith
    _ = 2 ^ j * (‖𝓕 (hFun 0) ξ‖ * |ξ| ^ j) := by ring
    _ ≤ 2 ^ j * max 1 C := by gcongr; exact h2.trans (le_max_right _ _)

private theorem norm_le_of_decay {f : ℝ → ℂ} {K : ℝ} (hK : ∀ ξ : ℝ, (1 + |ξ|) ^ 2 * ‖f ξ‖ ≤ K)
    (ξ : ℝ) : ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
  have hpos : 0 < (1 + |ξ|) ^ 2 := by positivity
  rw [Real.rpow_neg (by positivity), Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hK ξ

private theorem integrable_of_decay {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ ξ : ℝ, (1 + |ξ|) ^ 2 * ‖f ξ‖ ≤ K) : Integrable f := by
  refine Integrable.mono' ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
    (by norm_num)).const_mul K) hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  exact norm_le_of_decay hK ξ

-- The kernel `κ = 𝓕⁻¹ (w²)`: its Fourier transform equals `1` on `[6/5, 9/5]`.
private noncomputable def kernel : ℝ → ℂ := 𝓕⁻ (hFun 0)

private theorem kernel_apply (ξ : ℝ) : kernel ξ = 𝓕 (hFun 0) (-ξ) :=
  Real.fourierInv_eq_fourier_neg _ _

private theorem continuous_kernel : Continuous kernel := by
  rw [show kernel = fun ξ => 𝓕 (hFun 0) (-ξ) from funext kernel_apply]
  exact continuous_fourier_hFun_zero.comp continuous_neg

private theorem kernel_decay (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ j * ‖kernel ξ‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := fourier_hFun_zero_decay j
  exact ⟨K, hK0, fun ξ => by rw [kernel_apply, ← abs_neg ξ]; exact hK (-ξ)⟩

private theorem integrable_kernel : Integrable kernel := by
  obtain ⟨K, -, hK⟩ := kernel_decay 2
  exact integrable_of_decay continuous_kernel hK

private theorem fourier_kernel {u : ℝ} (hu : u ∈ Set.Icc (6 / 5 : ℝ) (9 / 5)) :
    𝓕 kernel u = 1 := by
  obtain ⟨K, -, hK⟩ := fourier_hFun_zero_decay 2
  have hinv : 𝓕 kernel = hFun 0 := Continuous.fourier_fourierInv_eq (contDiff_hFun 0).continuous
    integrable_hFun_zero (integrable_of_decay continuous_fourier_hFun_zero hK)
  rw [hinv, hFun_zero_apply, weight_eq_one hu]
  norm_num


-- An exponential polynomial is bounded by its sum of absolute coefficients.
private theorem norm_expPoly_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (lam : ι → ℝ)
    (y : ℝ) : ‖∑ k ∈ s, a k * cexp (↑(lam k * y) * I)‖ ≤ ∑ k ∈ s, ‖a k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

private theorem continuous_expPoly {ι : Type*} (s : Finset ι) (a : ι → ℂ) (lam : ι → ℝ) :
    Continuous fun y : ℝ => ∑ k ∈ s, a k * cexp (↑(lam k * y) * I) := by
  fun_prop

-- Reproducing identity: `F(x) = ∫ κ(ξ) e(ξ) F(x - c ξ) dξ`.
private theorem expPoly_eq_integral {ι : Type*} (s : Finset ι) (a : ι → ℂ) (lam : ι → ℝ)
    {Λ₀ Λ : ℝ} (hΛ : 0 < Λ) (hlam : ∀ k ∈ s, lam k ∈ Set.Icc Λ₀ (Λ₀ + Λ)) (x : ℝ) :
    ∑ k ∈ s, a k * cexp (↑(lam k * x) * I) =
      ∫ ξ : ℝ, kernel ξ * cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
        ∑ k ∈ s, a k * cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I) := by
  have hint : ∀ k ∈ s, Integrable fun ξ : ℝ =>
      kernel ξ * cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
        (a k * cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I)) := by
    intro k _
    have : (fun ξ : ℝ => kernel ξ * cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
        (a k * cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I))) = fun ξ => kernel ξ *
        (cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
          (a k * cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I))) := by
      funext ξ; ring
    rw [this]
    refine integrable_kernel.mul_bdd (c := ‖a k‖) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul, mul_one]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hu : 6 / 5 + 3 / 5 * (lam k - Λ₀) / Λ ∈ Set.Icc (6 / 5 : ℝ) (9 / 5) := by
    obtain ⟨h1, h2⟩ := hlam k hk
    have h3 : 0 ≤ (lam k - Λ₀) / Λ := div_nonneg (by linarith) hΛ.le
    have h4 : (lam k - Λ₀) / Λ ≤ 1 := (div_le_one hΛ).mpr (by linarith)
    constructor
    · have : 0 ≤ 3 / 5 * (lam k - Λ₀) / Λ := by rw [mul_div_assoc]; positivity
      linarith
    · have : 3 / 5 * (lam k - Λ₀) / Λ ≤ 3 / 5 := by
        rw [mul_div_assoc]; nlinarith
      linarith
  have h1 := fourier_kernel hu
  rw [Real.fourier_real_eq_integral_exp_smul] at h1
  calc a k * cexp (↑(lam k * x) * I)
      = a k * cexp (↑(lam k * x) * I) * ∫ v : ℝ,
          cexp (↑(-2 * π * v * (6 / 5 + 3 / 5 * (lam k - Λ₀) / Λ)) * I) • kernel v := by
        rw [h1, mul_one]
    _ = ∫ v : ℝ, a k * cexp (↑(lam k * x) * I) *
          (cexp (↑(-2 * π * v * (6 / 5 + 3 / 5 * (lam k - Λ₀) / Λ)) * I) • kernel v) :=
        (integral_const_mul _ _).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only
        rw [smul_eq_mul]
        have e : cexp (↑(lam k * x) * I) *
            cexp (↑(-2 * π * ξ * (6 / 5 + 3 / 5 * (lam k - Λ₀) / Λ)) * I) =
            cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
              cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          field_simp
          ring
        calc a k * cexp (↑(lam k * x) * I) *
              (cexp (↑(-2 * π * ξ * (6 / 5 + 3 / 5 * (lam k - Λ₀) / Λ)) * I) * kernel ξ)
            = a k * kernel ξ * (cexp (↑(lam k * x) * I) *
              cexp (↑(-2 * π * ξ * (6 / 5 + 3 / 5 * (lam k - Λ₀) / Λ)) * I)) := by ring
          _ = _ := by rw [e]; ring


-- Local average bound for exponential polynomials with frequencies in an interval of length `Λ`.
private theorem norm_expPoly_le_integral {ι : Type*} (s : Finset ι) (a : ι → ℂ) (lam : ι → ℝ)
    {Λ₀ Λ : ℝ} (hΛ : 0 < Λ) (hlam : ∀ k ∈ s, lam k ∈ Set.Icc Λ₀ (Λ₀ + Λ)) {j : ℕ} {K M : ℝ}
    (hK : ∀ ξ : ℝ, (1 + |ξ|) ^ (j + 2) * ‖kernel ξ‖ ≤ K) (hM : ∀ ξ, ‖kernel ξ‖ ≤ M)
    (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ‖∑ k ∈ s, a k * cexp (↑(lam k * x) * I)‖ ≤
      M * (5 * Λ / (6 * π)) * (∫ y in (x - 6 * π / 5 / Λ * R)..(x + 6 * π / 5 / Λ * R),
        ‖∑ k ∈ s, a k * cexp (↑(lam k * y) * I)‖) +
      K * (∑ k ∈ s, ‖a k‖) / R ^ j * ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
  set f : ℝ → ℝ := fun y => ‖∑ k ∈ s, a k * cexp (↑(lam k * y) * I)‖ with hf
  set c : ℝ := 6 * π / 5 / Λ with hc
  set S : ℝ := ∑ k ∈ s, ‖a k‖ with hS
  have hc0 : 0 < c := by positivity
  have hfc : Continuous f := (continuous_expPoly s a lam).norm
  have hfS : ∀ y, f y ≤ S := norm_expPoly_le_sum s a lam
  have hf0 : ∀ y, 0 ≤ f y := fun y => norm_nonneg _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hRj : 0 < R ^ j := pow_pos hR j
  -- Pointwise majorant of the integrand.
  have hpt : ∀ ξ : ℝ, ‖kernel ξ‖ * f (x - c * ξ) ≤
      M * (Set.Icc (-R) R).indicator (fun ξ => f (x - c * ξ)) ξ +
        K * S / R ^ j * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
    intro ξ
    have hK0 : 0 ≤ K := ((mul_nonneg (by positivity) (norm_nonneg _)).trans (hK 0))
    have hS0 : 0 ≤ S := (hf0 0).trans (hfS 0)
    by_cases hξ : ξ ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hξ]
      have : 0 ≤ K * S / R ^ j * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by positivity
      nlinarith [hM ξ, hf0 (x - c * ξ)]
    · rw [Set.indicator_of_notMem hξ, mul_zero, zero_add]
      have hRξ : R < |ξ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
        rcases hξ with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have hpos : 0 < R ^ j * (1 + |ξ|) ^ 2 := by positivity
      have h1 : ‖kernel ξ‖ * (R ^ j * (1 + |ξ|) ^ 2) ≤ K :=
        calc ‖kernel ξ‖ * (R ^ j * (1 + |ξ|) ^ 2)
            ≤ ‖kernel ξ‖ * ((1 + |ξ|) ^ j * (1 + |ξ|) ^ 2) := by
              gcongr; linarith
          _ = (1 + |ξ|) ^ (j + 2) * ‖kernel ξ‖ := by ring
          _ ≤ K := hK ξ
      have h2 : ‖kernel ξ‖ ≤ K / (R ^ j * (1 + |ξ|) ^ 2) := (le_div_iff₀ hpos).mpr h1
      have h3 : (1 + ‖ξ‖) ^ (-(2 : ℝ)) = 1 / (1 + |ξ|) ^ 2 := by
        rw [Real.rpow_neg (by positivity), Real.norm_eq_abs,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      rw [h3]
      calc ‖kernel ξ‖ * f (x - c * ξ) ≤ K / (R ^ j * (1 + |ξ|) ^ 2) * S :=
            mul_le_mul h2 (hfS _) (hf0 _) (by positivity)
        _ = K * S / R ^ j * (1 / (1 + |ξ|) ^ 2) := by field_simp
  have hint1 : Integrable ((Set.Icc (-R) R).indicator fun ξ => f (x - c * ξ)) :=
    ((hfc.comp (continuous_const.sub (continuous_const.mul continuous_id))).integrableOn_Icc
      ).integrable_indicator measurableSet_Icc
  have hint2 : Integrable fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(2 : ℝ)) :=
    integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num)
  have hsub : ∫ ξ in Set.Icc (-R) R, f (x - c * ξ) =
      5 * Λ / (6 * π) * ∫ y in (x - c * R)..(x + c * R), f y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_mul f hc0.ne' x, smul_eq_mul, mul_neg, sub_neg_eq_add,
      hc]
    congr 1
    field_simp
  rw [expPoly_eq_integral s a lam hΛ hlam x]
  calc ‖∫ ξ : ℝ, kernel ξ * cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
        ∑ k ∈ s, a k * cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I)‖
      ≤ ∫ ξ : ℝ, ‖kernel ξ * cexp (↑(-2 * π * ξ * (6 / 5 - 3 / 5 * Λ₀ / Λ)) * I) *
        ∑ k ∈ s, a k * cexp (↑(lam k * (x - 6 * π / 5 / Λ * ξ)) * I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ : ℝ, ‖kernel ξ‖ * f (x - c * ξ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [hf, hc]
        rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∫ ξ : ℝ, (M * (Set.Icc (-R) R).indicator (fun ξ => f (x - c * ξ)) ξ +
          K * S / R ^ j * (1 + ‖ξ‖) ^ (-(2 : ℝ))) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
          mul_nonneg (norm_nonneg _) (hf0 _)) ((hint1.const_mul M).add (hint2.const_mul _))
          (Filter.Eventually.of_forall hpt)
    _ = M * (∫ ξ in Set.Icc (-R) R, f (x - c * ξ)) +
          K * S / R ^ j * ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by
        rw [integral_add (hint1.const_mul M) (hint2.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator measurableSet_Icc]
    _ = _ := by rw [hsub]; ring


private theorem exists_kernel_bound : ∃ M : ℝ, ∀ ξ, ‖kernel ξ‖ ≤ M := by
  obtain ⟨K, -, hK⟩ := kernel_decay 0
  exact ⟨K, fun ξ => by simpa using hK ξ⟩

private theorem integral_one_add_norm_nonneg : 0 ≤ ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(2 : ℝ)) :=
  integral_nonneg fun ξ => by positivity


/-- **Local averages of exponential sums.** For every natural $j$ there are constants
$A, B \ge 0$ with the following property. Let $(\lambda_k)$ be finitely many real frequencies in
an interval $[\Lambda_0, \Lambda_0 + \Lambda]$ with $\Lambda > 0$, let $a_k$ be complex and
$F(y) = \sum_k a_k e^{i \lambda_k y}$. Then for all real $x$ and $w > 0$,
$$|F(x)| \le A \Lambda \int_{x - w}^{x + w} |F(y)|\, dy
  + B \frac{\sum_k |a_k|}{(\Lambda w)^j}.$$ -/
public theorem exists_norm_sum_mul_cexp_le_integral (j : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {ι : Type*} (s : Finset ι) (a : ι → ℂ) (lam : ι → ℝ)
      (Λ₀ Λ : ℝ), 0 < Λ → (∀ k ∈ s, lam k ∈ Set.Icc Λ₀ (Λ₀ + Λ)) → ∀ x w : ℝ, 0 < w →
      ‖∑ k ∈ s, a k * cexp (↑(lam k * x) * I)‖ ≤
        A * Λ * (∫ y in (x - w)..(x + w), ‖∑ k ∈ s, a k * cexp (↑(lam k * y) * I)‖) +
          B * (∑ k ∈ s, ‖a k‖) / (Λ * w) ^ j := by
  obtain ⟨M, hM⟩ := exists_kernel_bound
  obtain ⟨K, hK0, hK⟩ := kernel_decay (j + 2)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * (5 / (6 * π)), K * (∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(2 : ℝ))) * (6 * π / 5) ^ j,
    by positivity, mul_nonneg (mul_nonneg hK0 integral_one_add_norm_nonneg) (by positivity),
    fun s a lam Λ₀ Λ hΛ hlam x w hw => ?_⟩
  have hR : 0 < 5 * Λ * w / (6 * π) := by positivity
  have key := norm_expPoly_le_integral s a lam hΛ hlam hK hM x hR
  have hwin : 6 * π / 5 / Λ * (5 * Λ * w / (6 * π)) = w := by field_simp
  rw [hwin] at key
  set Q := ∫ y in (x - w)..(x + w), ‖∑ k ∈ s, a k * cexp (↑(lam k * y) * I)‖
  set I₂ := ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(2 : ℝ))
  set S := ∑ k ∈ s, ‖a k‖
  refine key.trans (le_of_eq ?_)
  simp only [div_pow, mul_pow]
  field_simp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

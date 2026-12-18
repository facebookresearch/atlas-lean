/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound
public import MathlibExt.Analysis.MellinInverseComparisonOfMeasures
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant

/-!
# Comparing the integrals of `J(U*)` for comparable measures

Let `d, M > 0`, `γ(s) = M^s Γ(s)²`, `m ≥ 2` and `σ > 1/2`. If positive measures `μ_j`, `μ'_j` on
`(0, ∞)` integrate `t^{-σ}` and `∫_0^x μ_j((0, t]) dt ≤ ∫_0^x μ'_j((0, t]) dt` for all `j` and
`x ≥ 0`, then
`∫_σ d^{s-1/2} γ(s+1/2) ∏ μ̂_j(s) (s-1/2)^{-m} ds/2πi` is at most the same integral with the `μ'_j`.

## Proof

`d^{s-1/2} γ(s+1/2) = d^{-1/2} M^{1/2} (dM)^s Γ(s+1/2)²`
(`MetaMathlibExt.OesterleDominatingSeriesBound.cpow_split`), and `Γ(s+1/2)` is the transform of the
Γ measure (`MetaMathlibExt.OesterleDominatingSeriesBound.transform_gammaMeasure`). So each side is
`d^{-1/2} M^{1/2}` times the inverse Mellin transform of Lemme 3 at `x = (dM)^{-1}` for the measures
`μ_Γ, μ_Γ, μ_1, …, μ_r` and `a = 1/2`, and Lemme 3
(`MetaMathlibExt.mellinInv_prod_transform_le_of_integrated_le`) compares them.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleDominatingSeriesBound
open scoped ComplexOrder

namespace OesterleKernelIntegralComparison

-- The integrand of `J(U*)`'s kernel integral with the measures `μ_j`, at `σ + it`.
private theorem integrand_eq {d M σ : ℝ} (hd : 0 < d) (hM : 0 < M) (hσ : 0 < σ) {r m : ℕ}
    (μ : Fin r → Measure ℝ) (t : ℝ) :
    (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
        (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
        (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹ =
      ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((((1 : ℝ) * (d * M)⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) •
          ((∏ j : Fin (r + 2), ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I))
              ∂(Fin.cons gammaMeasure (Fin.cons gammaMeasure μ) : Fin (r + 2) → Measure ℝ) j) *
            (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹)) := by
  have hre : -1 / 2 < ((σ : ℂ) + t * I).re := by simp; linarith
  have h := cpow_split hd hM zero_le_one ((σ : ℂ) + t * I)
  rw [ofReal_one, one_cpow, mul_one] at h
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero,
    transform_gammaMeasure hre, smul_eq_mul]
  simp only [Fin.cons_succ]
  calc _ = ((d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) * (M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2)) *
        (Gamma ((σ : ℂ) + t * I + 1 / 2) * (Gamma ((σ : ℂ) + t * I + 1 / 2) *
          ∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹) := by ring
    _ = _ := by rw [h]; ring

end OesterleKernelIntegralComparison

open OesterleKernelIntegralComparison

/-- **Comparing the integrals of `J(U*)` for comparable measures.** Let `d, M > 0`, put
`γ(s) = M^s Γ(s)²`, let `m ≥ 2` be an integer and `σ > 1/2`, and let `μ_1, …, μ_r` and
`μ'_1, …, μ'_r` be positive measures on `(0, ∞)` with `∫ t^{-σ} dμ_j(t) < ∞` and
`∫ t^{-σ} dμ'_j(t) < ∞` for each `j`, such that `∫_0^x μ_j((0, t]) dt ≤ ∫_0^x μ'_j((0, t]) dt` for
every `j` and every `x ≥ 0`. Then
$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \, \hat\mu_1(s) \cdots
  \hat\mu_r(s) \, (s - \tfrac12)^{-m} \, \frac{ds}{2\pi i} \le
  \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \,
  \hat\mu'_1(s) \cdots \hat\mu'_r(s) \, (s - \tfrac12)^{-m} \, \frac{ds}{2\pi i},$$
both sides being real; moreover the integrand on the left is integrable on the line and the left
side is nonnegative.

Here the measures are measures `μ j`, `μ' j` on `ℝ` restricted to `Ioi 0`,
`μ̂_j(s) = ∫ t in Ioi 0, t ^ (-s) ∂μ j`, the integrals of the hypothesis are lower Lebesgue
integrals over `Ioc 0 x`, the line integrals are `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the
order of `ComplexOrder`.

Source: recomputed; it is the comparison step of Oesterlé's (3.4.3), J. Oesterlé, *Nombres de
classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122
(1985), 309–323, §3.4 (p. 317). -/
theorem kernelIntegral_le_of_integrated_le {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {r m : ℕ}
    (hm : 2 ≤ m) {σ : ℝ} (hσ : 1 / 2 < σ) (μ μ' : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j))
    (hμ' : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ' j))
    (hle : ∀ j, ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, μ j (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, μ' j (Ioc 0 t)) :
    Integrable (fun t : ℝ =>
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹) ∧
    0 ≤ (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹ ∧
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹ ≤
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ' j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹ := by
  have hσ0 : 0 < σ := by linarith
  set ν : Fin (r + 2) → Measure ℝ := Fin.cons gammaMeasure (Fin.cons gammaMeasure μ)
  set ν' : Fin (r + 2) → Measure ℝ := Fin.cons gammaMeasure (Fin.cons gammaMeasure μ')
  have hΓ : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) gammaMeasure :=
    integrableOn_gammaMeasure (by linarith)
  have hν : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν j) := fun j =>
    Fin.cases hΓ (Fin.cases hΓ hμ) j
  have hν' : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν' j) := fun j =>
    Fin.cases hΓ (Fin.cases hΓ hμ') j
  have hleν : ∀ j, ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, ν j (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, ν' j (Ioc 0 t) := fun j =>
    Fin.cases (fun _ _ => le_rfl) (Fin.cases (fun _ _ => le_rfl) hle) j
  have hx : (0 : ℝ) < 1 * (d * M)⁻¹ := by positivity
  have h3 := mellinInv_prod_transform_le_of_integrated_le hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hσ ν ν' hν hν' hleν hx
  have hc : (0 : ℂ) ≤ ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ))
  have key : ∀ (κ : Fin r → Measure ℝ),
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂κ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹ =
        ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          mellinInv σ (fun s => (∏ j : Fin (r + 2), ∫ u in Ioi 0, (u : ℂ) ^ (-s)
            ∂(Fin.cons gammaMeasure (Fin.cons gammaMeasure κ) : Fin (r + 2) → Measure ℝ) j) *
              ((s - 1 / 2) ^ m)⁻¹) (1 * (d * M)⁻¹) := by
    intro κ
    rw [mellinInv, integral_congr_ae (Filter.Eventually.of_forall fun t =>
      integrand_eq hd hM hσ0 κ t), integral_const_mul, mul_smul_comm]
  have h2 := mellinInv_prod_transform_inv_sub_pow hm (by linarith : (1 / 2 : ℝ) < σ) ν hν
  simp only [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at h3 h2
  refine ⟨?_, ?_, ?_⟩
  · refine ((h2.1 _ hx).const_mul ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    exact (integrand_eq hd hM hσ0 μ t).symm
  · rw [key μ]; exact mul_nonneg hc (h2.2.2.1 _ hx)
  · rw [key μ, key μ']
    exact mul_le_mul_of_nonneg_left h3 hc

/-- **Comparing the integrals of `J(U*)` for comparable measures.** Let `-d` be a fundamental
discriminant with `d > 4`, let `M > 0`, put `γ(s) = M^s Γ(s)²`, let `σ > 1`, and let
`μ_1, …, μ_r` and `μ'_1, …, μ'_r` be positive measures on `(0, ∞)` with `∫ t^{-σ} dμ_j(t) < ∞` and
`∫ t^{-σ} dμ'_j(t) < ∞` for each `j`, such that `∫_0^x μ_j((0, t]) dt ≤ ∫_0^x μ'_j((0, t]) dt` for
every `j` and every `x ≥ 0`. Then, with the kernel `(s - 1/2)^{-3}` of Oesterlé's (3.4.2),
$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \, \hat\mu_1(s) \cdots
  \hat\mu_r(s) \, (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le
  \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \,
  \hat\mu'_1(s) \cdots \hat\mu'_r(s) \, (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i},$$
both sides being real; moreover the integrand on the left is integrable on the line and the left
side is nonnegative.

Here the measures are measures `μ j`, `μ' j` on `ℝ` restricted to `Ioi 0`,
`μ̂_j(s) = ∫ t in Ioi 0, t ^ (-s) ∂μ j`, the integrals of the hypothesis are lower Lebesgue
integrals over `Ioc 0 x`, the line integrals are `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the
order of `ComplexOrder`. This is `kernelIntegral_le_of_integrated_le` at `m = 3`.

Source: recomputed; it is the comparison step of Oesterlé's (3.4.3), J. Oesterlé, *Nombres de
classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (p. 317). -/
theorem kernelIntegral_le_of_integrated_le_of_fundamental {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {r : ℕ} {σ : ℝ} (hσ : 1 < σ) (μ μ' : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j))
    (hμ' : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ' j))
    (hle : ∀ j, ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, μ j (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, μ' j (Ioc 0 t)) :
    Integrable (fun t : ℝ =>
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ∧
    0 ≤ (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ ∧
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ ≤
      (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂μ' j) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ :=
  kernelIntegral_le_of_integrated_le (by have : (4 : ℝ) < d := by exact_mod_cast hd
                                         linarith) hM (m := 3) (by norm_num) (by linarith)
    μ μ' hμ hμ' hle

end MetaMathlibExt

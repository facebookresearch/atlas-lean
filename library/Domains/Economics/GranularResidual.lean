/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Probability.Statistics.Survival.ProcessAsymptotics

/-!
# The granular residual maximizes the correlation with TFP

$N$ firms have sales $S_i$, sales shares $s_i = S_i / Y > 0$, and productivity growth rates
$g_i = f + \gamma \hat A_i$ with $\gamma > 0$, driven by a common factor $f$ and square-integrable,
uncorrelated firm shocks $\hat A_i$ with a common variance $\sigma^2 > 0$. TFP growth is
$\hat\Lambda = \sum_i s_i \hat A_i$. If the shares of the first $K$ firms are not all equal, then
among the residuals $\sum_{i \le K} w_i g_i$ with nonzero weights summing to zero, the granular
residual $\Gamma$, the sales-weighted deviation of the growth rates of the first $K$ firms from
their mean, has the largest correlation with $\hat\Lambda$, and exactly its positive multiples
attain it.

## Main results

* `Domains.Economics.GranularResidual.correlation_with_tfp_le_granular_residual`: the statement for
  the first $K$ firms, whatever their size.
* `Domains.Economics.GranularResidual.granular_residual_maximizes_correlation_with_tfp`: the
  statement for the $K$ largest firms.

## Conventions

* The random variables are real functions on a probability space $(\Omega, \mu)$; the shocks are
  `MeasureTheory.MemLp` with exponent $2$, with vanishing `ProbabilityTheory.covariance` for
  $i \ne j$ and common `ProbabilityTheory.variance`.
* The correlation is main's `CDIS.correlation`.
* The first $K$ firms are the images of `Fin K` under `Fin.castLE`, a residual is given by its
  weight vector `Fin K → ℝ`, and a positive multiple of $\Gamma$ is `c • Γ` with $c > 0$.

Method: `MathlibExt.Probability.Statistics.ProcessAsymptotics.covariance_sum_uncorrelated` and
Cauchy–Schwarz.

Related declarations: `WantedExt.Biology.Ecology.MoranEffectWanted.correlation`,
`ProbabilityTheory.variance_sum_const_mul_of_pairwise_indepFun` and
`WantedExt.Economics.EfficientRoundaboutEconomyWanted.efficientTFP`.

## References

* [X. Gabaix, *The granular origins of aggregate fluctuations*, NBER Working Paper 15286 (August
  2009) (Section 4.1, equations (35)–(39) and Definition 1; Appendix B, Lemma 1; pp. 16–17 and
  37–38)][gabaix2009granular], as credited on the repository page [The granular residual maximizes correlation with TFP](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/Economics/general-equilibrium/production-networks/granular-origins-of-aggregate-fluctuations/the-granular-residual-maximizes-correlation-with-tfp.md)
  (not read; unverified)
-/

public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.ProcessAsymptotics

namespace Domains.Economics.GranularResidual

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Correlation with TFP is largest at the granular residual.** Consider $N$ firms, firm $i$ with
sales $S_i$ in the previous year, and a normalization $Y$ with sales shares $s_i = S_i/Y > 0$.
Productivity growth rates are $g_i = f + \gamma\hat A_i$, with $\gamma > 0$, a common factor $f$,
and firm productivity shocks $\hat A_1, \dots, \hat A_N$, square-integrable random variables on a
probability space that are uncorrelated with common variance $\sigma^2 > 0$. TFP growth is
$\hat\Lambda = \sum_{i=1}^N s_i\hat A_i$. For $K \le N$, consider residuals
$\Gamma' = \sum_{i=1}^K w_i g_i$ of the first $K$ firms with weights satisfying
$\sum_{i=1}^K w_i = 0$, not all zero. The *granular residual* is

$$\Gamma = \frac{\sum_{i=1}^K S_i\,(g_i - \bar g)}{\sum_{i=1}^K S_i}, \qquad
\bar g = \frac1K\sum_{i=1}^K g_i.$$

Assume $s_1, \dots, s_K$ are not all equal, which forces $K \ge 2$. Then $\Gamma$ is such a
residual, and among such residuals $\operatorname{corr}(\hat\Lambda, \Gamma')$ is maximized exactly
by the positive multiples of $\Gamma$. Here $\operatorname{corr}(X, Z) = \operatorname{Cov}(X, Z) /
(\sqrt{\operatorname{Var} X}\,\sqrt{\operatorname{Var} Z})$ is the correlation; both variances are
positive for $\hat\Lambda$ and for such residuals, so no degenerate case arises.

The firms $1, \dots, K$ need not be the largest.

Source: derived here. -/
theorem correlation_with_tfp_le_granular_residual (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N K : ℕ} (hKN : K ≤ N) (S : Fin N → ℝ) (Y : ℝ) (s : Fin N → ℝ) (hs : ∀ i, s i = S i / Y)
    (hs₀ : ∀ i, 0 < s i) (hne : ∃ i j : Fin K, s (Fin.castLE hKN i) ≠ s (Fin.castLE hKN j))
    (A : Fin N → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 μ) (σ : ℝ) (hσ : 0 < σ ^ 2)
    (hvar : ∀ i, variance (A i) μ = σ ^ 2) (hcov : ∀ i j, i ≠ j → covariance (A i) (A j) μ = 0)
    (f : Ω → ℝ) (γ : ℝ) (hγ : 0 < γ) (g : Fin N → Ω → ℝ) (hg : ∀ i ω, g i ω = f ω + γ * A i ω) :
    let Λ : Ω → ℝ := fun ω => ∑ i, s i * A i ω
    let residual : (Fin K → ℝ) → Ω → ℝ := fun w ω => ∑ i, w i * g (Fin.castLE hKN i) ω
    let gbar : Ω → ℝ := fun ω => (∑ i : Fin K, g (Fin.castLE hKN i) ω) / K
    let Γ : Ω → ℝ := fun ω =>
      (∑ i : Fin K, S (Fin.castLE hKN i) * (g (Fin.castLE hKN i) ω - gbar ω)) /
        ∑ i : Fin K, S (Fin.castLE hKN i)
    (∃ v : Fin K → ℝ, ∑ i, v i = 0 ∧ v ≠ 0 ∧ residual v = Γ) ∧
      ∀ w : Fin K → ℝ, ∑ i, w i = 0 → w ≠ 0 →
        CDIS.correlation Λ (residual w) μ ≤ CDIS.correlation Λ Γ μ ∧
          (CDIS.correlation Λ (residual w) μ = CDIS.correlation Λ Γ μ ↔
            ∃ c : ℝ, 0 < c ∧ residual w = c • Γ) := by
  intro Λ residual gbar Γ
  set e : Fin K → Fin N := Fin.castLE hKN with he
  have he_inj : Function.Injective e := Fin.castLE_injective hKN
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hK : (K : ℝ) ≠ 0 := by
    have : 0 < K := Fin.pos i₀
    positivity
  have hN : 0 < N := lt_of_lt_of_le (Fin.pos i₀) hKN
  have hY : Y ≠ 0 := by
    intro hY0
    have h := hs₀ ⟨0, hN⟩
    rw [hs, hY0, div_zero] at h
    exact lt_irrefl _ h
  have hS : ∀ i, S i = s i * Y := fun i => by rw [hs i, div_mul_cancel₀ _ hY]
  set T : ℝ := ∑ k : Fin K, s (e k) with hT
  have hT₀ : 0 < T := Finset.sum_pos (fun k _ => hs₀ _) ⟨i₀, Finset.mem_univ _⟩
  set d : Fin K → ℝ := fun k => s (e k) - T / K with hd
  have hd₀ : d ≠ 0 := by
    intro h
    apply hij
    have h1 := congrFun h i₀
    have h2 := congrFun h j₀
    simp only [hd, Pi.zero_apply, sub_eq_zero] at h1 h2
    rw [h1, h2]
  set C : ℝ := Real.sqrt (∑ i, s i ^ 2) with hC
  have hC₀ : 0 < C := Real.sqrt_pos.mpr
    (Finset.sum_pos (fun i _ => pow_pos (hs₀ i) 2) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  -- A residual whose weights sum to zero is a combination of the shocks alone.
  have hres : ∀ w : Fin K → ℝ, ∑ i, w i = 0 →
      residual w = fun ω => ∑ k, (γ * w k) * A (e k) ω := by
    intro w hw
    funext ω
    have h : ∑ k, w k * g (e k) ω = (∑ k, w k) * f ω + ∑ k, (γ * w k) * A (e k) ω := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg]
      ring
    simpa only [hw, zero_mul, zero_add] using h
  -- The covariances of the shocks in the form of `covariance_sum_uncorrelated`.
  have hcovA : ∀ i i', covariance (fun ω => A i ω) (fun ω => A i' ω) μ =
      if i = i' then σ ^ 2 else 0 := fun i i' => by
    split_ifs with h
    · rw [h, covariance_self (hA i').aestronglyMeasurable.aemeasurable, hvar]
    · exact hcov _ _ h
  -- The correlation of TFP growth with such a residual.
  have hcorr : ∀ w : Fin K → ℝ, ∑ i, w i = 0 →
      CDIS.correlation Λ (residual w) μ = (∑ k, d k * w k) / (C * Real.sqrt (∑ k, w k ^ 2)) := by
    intro w hw
    have hcovΛ : covariance Λ (residual w) μ = σ ^ 2 * γ * ∑ k, s (e k) * w k := by
      classical
      have hres' : residual w = fun ω =>
          ∑ i ∈ Finset.univ.map ⟨e, he_inj⟩, Function.extend e (fun k => γ * w k) 0 i * A i ω := by
        rw [hres w hw]
        funext ω
        simp [Finset.sum_map, he_inj.extend_apply]
      rw [hres', covariance_sum_uncorrelated (P' := μ) (fun ω i => A i ω) (fun _ => σ ^ 2) hA hcovA
        Finset.univ _ s _]
      simp only [Finset.univ_inter, Finset.sum_map, Function.Embedding.coeFn_mk,
        he_inj.extend_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hvarΛ : variance Λ μ = σ ^ 2 * ∑ i, s i ^ 2 := by
      have hm : AEMeasurable Λ μ :=
        Finset.aemeasurable_fun_sum _ fun i _ =>
          ((hA i).aestronglyMeasurable.aemeasurable.const_mul (s i))
      rw [← covariance_self hm]
      have h := covariance_sum_uncorrelated (P' := μ) (fun ω i => A i ω) (fun _ => σ ^ 2) hA hcovA
        Finset.univ Finset.univ s s
      simp only [Finset.inter_self] at h
      refine h.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hvarR : variance (residual w) μ = σ ^ 2 * γ ^ 2 * ∑ k, w k ^ 2 := by
      rw [hres w hw]
      have hm : AEMeasurable (fun ω => ∑ k, (γ * w k) * A (e k) ω) μ :=
        Finset.aemeasurable_fun_sum _ fun k _ =>
          ((hA (e k)).aestronglyMeasurable.aemeasurable.const_mul (γ * w k))
      rw [← covariance_self hm]
      have h := covariance_sum_uncorrelated (P' := μ) (fun ω k => A (e k) ω) (fun _ => σ ^ 2)
        (fun k => hA (e k)) (fun k k' => by
          split_ifs with hk
          · rw [hk, covariance_self (hA _).aestronglyMeasurable.aemeasurable, hvar]
          · exact hcov _ _ (he_inj.ne hk)) Finset.univ Finset.univ (fun k => γ * w k)
        fun k => γ * w k
      simp only [Finset.inter_self] at h
      refine h.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hsd : ∑ k, s (e k) * w k = ∑ k, d k * w k := by
      have : ∑ k, d k * w k = ∑ k, s (e k) * w k - T / K * ∑ k, w k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hd]
        ring
      rw [this, hw, mul_zero, sub_zero]
    change covariance Λ (residual w) μ / (Real.sqrt (variance Λ μ) *
      Real.sqrt (variance (residual w) μ)) = _
    rw [hcovΛ, hvarΛ, hvarR, hsd, Real.sqrt_mul hσ.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hσ.le, Real.sqrt_sq hγ.le, ← hC]
    have hσ₀ : Real.sqrt (σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    rcases eq_or_ne (Real.sqrt (∑ k, w k ^ 2)) 0 with h0 | h0
    · rw [h0]
      simp
    · field_simp
      rw [Real.sq_sqrt hσ.le]
      ring
  -- The weights of the granular residual.
  set v : Fin K → ℝ := T⁻¹ • d with hv
  have hΓ : residual v = Γ := by
    funext ω
    have hsumS : ∑ k : Fin K, S (e k) = T * Y := by
      simp only [hS, hT, Finset.sum_mul]
    have hg' : gbar ω = (∑ k, g (e k) ω) / K := rfl
    have hL : ∑ k, v k * g (e k) ω * (T * Y) =
        Y * ∑ k, s (e k) * g (e k) ω - Y * (T / K) * ∑ k, g (e k) ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hv, hd, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hR : ∑ k, S (e k) * (g (e k) ω - gbar ω) =
        Y * ∑ k, s (e k) * g (e k) ω - Y * (T / K) * ∑ k, g (e k) ω := by
      rw [hg']
      have h1 : ∑ k, S (e k) * (g (e k) ω - (∑ j, g (e j) ω) / K) =
          ∑ k, Y * (s (e k) * g (e k) ω) - (∑ k, s (e k)) * (Y * ((∑ j, g (e j) ω) / K)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hS]
        ring
      rw [h1, ← hT, ← Finset.mul_sum]
      ring
    change ∑ k, v k * g (e k) ω = (∑ k, S (e k) * (g (e k) ω - gbar ω)) / ∑ k, S (e k)
    rw [hsumS, eq_div_iff (mul_ne_zero hT₀.ne' hY), Finset.sum_mul, hR]
    exact hL
  have hv0 : ∑ i, v i = 0 := by
    have h : ∑ i, v i = T⁻¹ * (T - K * (T / K)) := by
      simp only [hv, hd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hT]
    rw [h, mul_div_cancel₀ _ hK, sub_self, mul_zero]
  have hvne : v ≠ 0 := smul_ne_zero (inv_ne_zero hT₀.ne') hd₀
  -- The residuals are linear in their weights.
  have hlin : ∀ (c : ℝ) (u : Fin K → ℝ), residual (c • u) = c • residual u := by
    intro c u
    funext ω
    change ∑ i, (c • u) i * g (e i) ω = c * ∑ i, u i * g (e i) ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  -- The Cauchy–Schwarz inequality in `EuclideanSpace ℝ (Fin K)`.
  let D : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 d
  have hinner : ∀ u : Fin K → ℝ, inner ℝ D (WithLp.toLp 2 u) = ∑ k, d k * u k := by
    intro u
    simp [D, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hnorm : ∀ u : Fin K → ℝ,
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin K))‖ = Real.sqrt (∑ k, u k ^ 2) := by
    intro u
    simp [EuclideanSpace.norm_eq]
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr (by simpa [D] using hd₀)
  have hcorrE : ∀ u : Fin K → ℝ, ∑ i, u i = 0 → CDIS.correlation Λ (residual u) μ =
      inner ℝ D (WithLp.toLp 2 u) / (C * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin K))‖) := by
    intro u hu
    rw [hcorr u hu, hinner, hnorm]
  have hcorrΓ : CDIS.correlation Λ Γ μ = ‖D‖ / C := by
    rw [← hΓ, hcorrE v hv0]
    have hV : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K)) = T⁻¹ • D := by
      simp [hv, D]
    rw [hV, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hT₀)]
    field_simp
  refine ⟨⟨v, hv0, hvne, hΓ⟩, fun w hw hw0 => ⟨?_, fun h => ?_, fun ⟨c, hc, hwc⟩ => ?_⟩⟩
  · rw [hcorrE w hw, hcorrΓ]
    have hWn : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin K))‖ :=
      norm_pos_iff.mpr (by simpa using hw0)
    rw [div_le_div_iff₀ (mul_pos hC₀ hWn) hC₀]
    nlinarith [real_inner_le_norm D (WithLp.toLp 2 w)]
  · rw [hcorrE w hw, hcorrΓ] at h
    have hWn : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin K))‖ :=
      norm_pos_iff.mpr (by simpa using hw0)
    have h1 : inner ℝ D (WithLp.toLp 2 w) /
        (‖D‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin K))‖) = 1 := by
      rw [div_eq_div_iff (mul_pos hC₀ hWn).ne' hC₀.ne'] at h
      rw [div_eq_one_iff_eq (mul_pos hDn hWn).ne']
      apply mul_right_cancel₀ hC₀.ne'
      linarith
    obtain ⟨-, r, hr, hrW⟩ := (real_inner_div_norm_mul_norm_eq_one_iff D _).mp h1
    refine ⟨r * T, mul_pos hr hT₀, ?_⟩
    have hwr : w = (r * T) • v := by
      have hw' : w = r • d := by
        have := congrArg WithLp.ofLp hrW
        simpa [D] using this
      rw [hw', hv, smul_smul, mul_assoc, mul_inv_cancel₀ hT₀.ne', mul_one]
    rw [hwr, hlin, hΓ]
  · have hcv : ∑ i, (c • v) i = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv0, mul_zero]
    rw [hwc, ← hΓ, ← hlin, hcorrE _ hcv, hcorrE v hv0, WithLp.toLp_smul, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hVn : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin K))‖ :=
      norm_pos_iff.mpr (by simpa using hvne)
    field_simp

/-- **The granular residual maximizes correlation with TFP.** Consider $N$ firms, firm $i$ with
sales $S_i$ in the previous year, and a normalization $Y$ with sales shares $s_i = S_i/Y > 0$.
Productivity growth rates are $g_i = f + \gamma\hat A_i$, with $\gamma > 0$, a common factor $f$,
and firm productivity shocks $\hat A_1, \dots, \hat A_N$, square-integrable random variables on a
probability space that are uncorrelated with common variance $\sigma^2 > 0$. TFP growth is
$\hat\Lambda = \sum_{i=1}^N s_i\hat A_i$. For the $K \le N$ largest firms, consider residuals
$\Gamma' = \sum_{i=1}^K w_i g_i$ with weights satisfying $\sum_{i=1}^K w_i = 0$, not all zero. The
*granular residual* is

$$\Gamma = \frac{\sum_{i=1}^K S_i\,(g_i - \bar g)}{\sum_{i=1}^K S_i}, \qquad
\bar g = \frac1K\sum_{i=1}^K g_i.$$

Assume $s_1, \dots, s_K$ are not all equal, which forces $K \ge 2$. Then $\Gamma$ is such a
residual, and among such residuals $\operatorname{corr}(\hat\Lambda, \Gamma')$ is maximized exactly
by the positive multiples of $\Gamma$. Here $\operatorname{corr}(X, Z) = \operatorname{Cov}(X, Z) /
(\sqrt{\operatorname{Var} X}\,\sqrt{\operatorname{Var} Z})$ is the correlation; both variances are
positive for $\hat\Lambda$ and for such residuals, so no degenerate case arises. The result holds
without the firms $1, \dots, K$ being the largest.

It is `correlation_with_tfp_le_granular_residual` for the $K$ largest firms.

Source: as stated on the repository page [The granular residual maximizes correlation with TFP](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/Economics/general-equilibrium/production-networks/granular-origins-of-aggregate-fluctuations/the-granular-residual-maximizes-correlation-with-tfp.md),
which credits [X. Gabaix, *The granular origins of aggregate fluctuations*, NBER Working Paper
15286 (August 2009) (Section 4.1, equations (35)–(39) and Definition 1; Appendix B, Lemma 1;
pp. 16–17 and 37–38)][gabaix2009granular] (not read; unverified). -/
theorem granular_residual_maximizes_correlation_with_tfp (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N K : ℕ} (hKN : K ≤ N) (S : Fin N → ℝ) (Y : ℝ) (s : Fin N → ℝ) (hs : ∀ i, s i = S i / Y)
    (hs₀ : ∀ i, 0 < s i)
    (_hlargest : ∀ (i : Fin K) (j : Fin N), K ≤ j.val → S j ≤ S (Fin.castLE hKN i))
    (hne : ∃ i j : Fin K, s (Fin.castLE hKN i) ≠ s (Fin.castLE hKN j))
    (A : Fin N → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 μ) (σ : ℝ) (hσ : 0 < σ ^ 2)
    (hvar : ∀ i, variance (A i) μ = σ ^ 2) (hcov : ∀ i j, i ≠ j → covariance (A i) (A j) μ = 0)
    (f : Ω → ℝ) (γ : ℝ) (hγ : 0 < γ) (g : Fin N → Ω → ℝ) (hg : ∀ i ω, g i ω = f ω + γ * A i ω) :
    let Λ : Ω → ℝ := fun ω => ∑ i, s i * A i ω
    let residual : (Fin K → ℝ) → Ω → ℝ := fun w ω => ∑ i, w i * g (Fin.castLE hKN i) ω
    let gbar : Ω → ℝ := fun ω => (∑ i : Fin K, g (Fin.castLE hKN i) ω) / K
    let Γ : Ω → ℝ := fun ω =>
      (∑ i : Fin K, S (Fin.castLE hKN i) * (g (Fin.castLE hKN i) ω - gbar ω)) /
        ∑ i : Fin K, S (Fin.castLE hKN i)
    (∃ v : Fin K → ℝ, ∑ i, v i = 0 ∧ v ≠ 0 ∧ residual v = Γ) ∧
      ∀ w : Fin K → ℝ, ∑ i, w i = 0 → w ≠ 0 →
        CDIS.correlation Λ (residual w) μ ≤ CDIS.correlation Λ Γ μ ∧
          (CDIS.correlation Λ (residual w) μ = CDIS.correlation Λ Γ μ ↔
            ∃ c : ℝ, 0 < c ∧ residual w = c • Γ) :=
  correlation_with_tfp_le_granular_residual μ hKN S Y s hs hs₀ hne A hA σ hσ hvar hcov f γ hγ g hg

end Domains.Economics.GranularResidual

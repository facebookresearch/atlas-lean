/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gamma
public import MathlibExt.Probability.Distributions.GammaMoments
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Maximal oxygen extraction under gamma-distributed capillary transit times

For a law of capillary transit times on $[0, \infty)$ with finite mean $\mu$ and a concave
single-capillary extraction fraction $Q$ with values in $[0, 1]$, the maximal oxygen extraction
fraction of the tissue is at most $Q(\mu)$. For the Crone–Renkin extraction $1 - e^{-k\tau}$ with
$k > 0$ and gamma-distributed transit times with shape $\alpha > 0$ and scale $\beta > 0$, of mean
$\mu$ and variance $\sigma^2$, it equals $1 - (1 + k\sigma^2/\mu)^{-\mu^2/\sigma^2}$. For fixed
$\mu > 0$ and $k > 0$, this value decreases strictly in the transit time heterogeneity
$\sigma > 0$ and tends to $1 - e^{-k\mu}$ as $\sigma \to 0^{+}$.
-/

public section

namespace Domains.Biology.Biophysics.MaximalOxygenExtraction

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

-- Jensen's inequality for a concave function on `[0, ∞)` with nonnegative values, without a
-- continuity hypothesis: a supporting line at the mean bounds the function.
private theorem integral_le_of_concaveOn_Ici (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Q : ℝ → ℝ) (h0 : ∀ᵐ τ ∂ν, 0 ≤ τ) (hint : Integrable id ν) (hQ : ConcaveOn ℝ (Ici 0) Q)
    (hQ0 : ∀ τ, 0 ≤ τ → 0 ≤ Q τ) : ∫ τ, Q τ ∂ν ≤ Q (∫ τ, τ ∂ν) := by
  set m := ∫ τ, τ ∂ν with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  by_cases hQi : Integrable Q ν
  swap
  · rw [integral_undef hQi]
    exact hQ0 m hm0
  rcases hm0.lt_or_eq with hmpos | hmz
  · -- A supporting line `τ ↦ Q m + c * (τ - m)` at the mean.
    set S := (fun σ => (Q σ - Q m) / (σ - m)) '' Ioi m with hS
    have hleft : ∀ τ, 0 ≤ τ → τ < m → ∀ σ, m < σ →
        (Q σ - Q m) / (σ - m) ≤ (Q m - Q τ) / (m - τ) := fun τ hτ hτm σ hσ =>
      hQ.slope_anti_adjacent (mem_Ici.mpr hτ) (mem_Ici.mpr (hm0.trans hσ.le)) hτm hσ
    have hne : S.Nonempty := ⟨_, m + 1, by simp, rfl⟩
    have hbdd : BddAbove S := ⟨(Q m - Q 0) / (m - 0), by
      rintro _ ⟨σ, hσ, rfl⟩
      exact hleft 0 le_rfl hmpos σ hσ⟩
    set c := sSup S with hc
    have hsup : ∀ τ, 0 ≤ τ → Q τ ≤ Q m + c * (τ - m) := by
      intro τ hτ
      rcases lt_trichotomy τ m with hτm | rfl | hmτ
      · have hcle : c ≤ (Q m - Q τ) / (m - τ) := csSup_le hne (by
          rintro _ ⟨σ, hσ, rfl⟩
          exact hleft τ hτ hτm σ hσ)
        rw [le_div_iff₀ (sub_pos.mpr hτm)] at hcle
        nlinarith
      · simp
      · have hle : (Q τ - Q m) / (τ - m) ≤ c := le_csSup hbdd ⟨τ, hmτ, rfl⟩
        rw [div_le_iff₀ (sub_pos.mpr hmτ)] at hle
        linarith
    have hid : Integrable (fun τ : ℝ => τ) ν := hint
    have hsub : Integrable (fun τ : ℝ => τ - m) ν := hid.sub (integrable_const m)
    have hg : Integrable (fun τ : ℝ => c * (τ - m)) ν := hsub.const_mul c
    have hint' : Integrable (fun τ => Q m + c * (τ - m)) ν := (integrable_const _).add hg
    have e1 : ∫ τ, (Q m + c * (τ - m)) ∂ν = ∫ _τ, Q m ∂ν + ∫ τ, c * (τ - m) ∂ν :=
      integral_add (integrable_const _) hg
    have e2 : ∫ τ, c * (τ - m) ∂ν = c * ∫ τ, (τ - m) ∂ν := integral_const_mul c _
    have e3 : ∫ τ, (τ - m) ∂ν = ∫ τ, τ ∂ν - ∫ _τ, m ∂ν := integral_sub hid (integrable_const m)
    calc ∫ τ, Q τ ∂ν ≤ ∫ τ, (Q m + c * (τ - m)) ∂ν :=
          integral_mono_ae hQi hint' (h0.mono fun τ hτ => hsup τ hτ)
      _ = Q m := by
          rw [e1, e2, e3, ← hm]
          simp
  · -- A zero mean forces `τ = 0` almost surely.
    have hae : ∀ᵐ τ ∂ν, τ = 0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae (f := id) h0 hint).mp hmz.symm
      filter_upwards [h] with τ hτ
      simpa using hτ
    rw [← hmz]
    refine le_of_eq ?_
    calc ∫ τ, Q τ ∂ν = ∫ _τ, Q 0 ∂ν := integral_congr_ae (hae.mono fun τ hτ => by rw [hτ])
      _ = Q 0 := by simp

-- For `0 < x < y` and `k > 0`, the chord slope of `t ↦ log (1 + k t)` from `0` decreases.
private theorem mul_log_lt_mul_log {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    x * Real.log (1 + k * y) < y * Real.log (1 + k * x) := by
  have hy : 0 < y := hx.trans hxy
  have hq : 0 < x / y := div_pos hx hy
  have hp : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have h := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr one_pos)
    (mem_Ioi.mpr (by positivity : (0 : ℝ) < 1 + k * y)) (by nlinarith) hp hq (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have harg : (1 - x / y) * 1 + x / y * (1 + k * y) = 1 + k * x := by
    field_simp
    ring
  rw [harg] at h
  have := mul_lt_mul_of_pos_left h hy
  rwa [← mul_assoc, mul_div_cancel₀ x hy.ne'] at this

/-- **Maximal oxygen extraction under gamma-distributed capillary transit times.** Let the
capillary transit times $\tau \ge 0$ of a tissue have a law $\nu$, a probability measure on
$[0, \infty)$ with finite mean $\mu = \int \tau \, d\nu(\tau)$ (for instance with a density $h$,
when $d\nu = h(\tau) \, d\tau$), and let $Q : [0, \infty) \to [0, 1]$ be the oxygen extraction
fraction of a single capillary as a function of its transit time. The maximal oxygen extraction
fraction is $\mathrm{OEF}_{\max} = \int Q(\tau) \, d\nu(\tau)$, which is
$\int_0^\infty h(\tau) Q(\tau) \, d\tau$ for a density $h$.

1. If $Q$ is concave on $[0, \infty)$, then $\mathrm{OEF}_{\max} \le Q(\mu)$, with equality when
   all transit times equal $\mu$, that is, for the point mass at $\mu$ (standard deviation
   $\sigma = 0$).
2. Let $\alpha > 0$, $\beta > 0$ and $k > 0$, and let the transit times have the gamma law with
   shape $\alpha$ and scale $\beta$ (rate $1/\beta$). Its mean is $\mu = \alpha\beta$ and its
   variance is $\sigma^2 = \alpha\beta^2$. Under the Crone–Renkin single-capillary model
   $Q(\tau) = 1 - e^{-k\tau}$ with rate constant $k$,
   $\mathrm{OEF}_{\max} = 1 - (1 + k\beta)^{-\alpha}
   = 1 - (1 + k\sigma^2/\mu)^{-\mu^2/\sigma^2}$.
3. For fixed $\mu > 0$ and $k > 0$, the value $1 - (1 + k\sigma^2/\mu)^{-\mu^2/\sigma^2}$ of
   case 2 is strictly decreasing in $\sigma > 0$ and tends to $1 - e^{-k\mu}$ as
   $\sigma \to 0^{+}$.

Source: Derived here from the [Maximal oxygen extraction under gamma-distributed
capillary transit times](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/excitable-membrane-models/neuronal-excitability-dendrites-and-microcirculation/capillary-transit-time-heterogeneity/maximal-oxygen-extraction-under-gamma-distributed-capillary-transit-times.md),
which credits [S. N. Jespersen and L. Østergaard, *The roles of cerebral blood flow, capillary
transit time heterogeneity, and oxygen tension in brain oxygenation and metabolism* (Materials and
methods, Modeling Oxygen Extraction Capacity as a Function of Tissue Oxygen Tension and Capillary
Transit Time Characteristics in Steady State; Results, Nonnegligible capillary transit time
heterogeneity reduces maximum oxygen extraction fraction relative to single transit time
kinetics)][jespersen2012roles] (not read; unverified). -/
theorem maximalOxygenExtraction_gamma :
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (Q : ℝ → ℝ),
        (∀ᵐ τ ∂ν, 0 ≤ τ) → Integrable id ν → ConcaveOn ℝ (Ici 0) Q →
        (∀ τ, 0 ≤ τ → 0 ≤ Q τ ∧ Q τ ≤ 1) →
        ∫ τ, Q τ ∂ν ≤ Q (∫ τ, τ ∂ν) ∧
          ∫ τ, Q τ ∂(Measure.dirac (∫ τ, τ ∂ν)) = Q (∫ τ, τ ∂ν)) ∧
    (∀ α β k : ℝ, 0 < α → 0 < β → 0 < k →
        ∫ τ, τ ∂(gammaMeasure α β⁻¹) = α * β ∧
        variance id (gammaMeasure α β⁻¹) = α * β ^ 2 ∧
        ∫ τ, (1 - Real.exp (-(k * τ))) ∂(gammaMeasure α β⁻¹) = 1 - (1 + k * β) ^ (-α) ∧
        ∀ μ σ : ℝ, μ = α * β → σ ^ 2 = α * β ^ 2 →
          1 - (1 + k * β) ^ (-α) = 1 - (1 + k * σ ^ 2 / μ) ^ (-(μ ^ 2 / σ ^ 2))) ∧
    (∀ μ k : ℝ, 0 < μ → 0 < k →
        StrictAntiOn (fun σ : ℝ => 1 - (1 + k * σ ^ 2 / μ) ^ (-(μ ^ 2 / σ ^ 2))) (Ioi 0) ∧
        Tendsto (fun σ : ℝ => 1 - (1 + k * σ ^ 2 / μ) ^ (-(μ ^ 2 / σ ^ 2))) (𝓝[>] 0)
          (𝓝 (1 - Real.exp (-(k * μ))))) := by
  refine ⟨fun ν _ Q h0 hint hQ hQb => ⟨integral_le_of_concaveOn_Ici ν Q h0 hint hQ
      fun τ hτ => (hQb τ hτ).1, by simp⟩, ?_, ?_⟩
  · intro α β k hα hβ hk
    have hr : 0 < β⁻¹ := inv_pos.mpr hβ
    have := isProbabilityMeasure_gammaMeasure hα hr
    have h1 : 1 + k * β ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [integral_id_gammaMeasure hα hr, div_inv_eq_mul]
    · rw [variance_id_gammaMeasure hα hr]
      field_simp
    · have hexp : Integrable (fun τ : ℝ => Real.exp (-k * τ)) (gammaMeasure α β⁻¹) :=
        integrable_exp_mul_gammaMeasure hα hr (by linarith)
      have hmgf := mgf_gammaMeasure_of_lt hα hr (show -k < β⁻¹ by linarith)
      rw [mgf] at hmgf
      simp only [id_eq] at hmgf
      simp only [← neg_mul]
      rw [integral_sub (integrable_const 1) hexp, hmgf]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      congr 1
      have hb : β⁻¹ / (β⁻¹ - -k) = (1 + k * β)⁻¹ := by
        rw [sub_neg_eq_add, inv_eq_one_div (1 + k * β),
          div_eq_div_iff (by positivity) (by positivity), one_mul, mul_add, mul_one, mul_comm k β,
          ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
      rw [hb, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    · intro μ σ hμ hσ
      have hk1 : k * σ ^ 2 / μ = k * β := by
        rw [hσ, hμ]
        field_simp
      have hk2 : μ ^ 2 / σ ^ 2 = α := by
        rw [hσ, hμ]
        field_simp
      rw [hk1, hk2]
  · intro μ k hμ hk
    -- The extraction is one minus `exp (-(μ² / σ²) * log (1 + k σ² / μ))`.
    have hG : ∀ σ : ℝ, (1 + k * σ ^ 2 / μ) ^ (-(μ ^ 2 / σ ^ 2)) =
        Real.exp (-(μ ^ 2 / σ ^ 2) * Real.log (1 + k * σ ^ 2 / μ)) := fun σ => by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    refine ⟨fun a ha b hb hab => ?_, ?_⟩
    · have ha : 0 < a := ha
      have hb : 0 < b := hb
      simp only [hG]
      have hkey := mul_log_lt_mul_log hk (div_pos (pow_pos ha 2) hμ)
        (div_lt_div_of_pos_right (pow_lt_pow_left₀ hab ha.le two_ne_zero) hμ)
      have hka : k * (a ^ 2 / μ) = k * a ^ 2 / μ := by ring
      have hkb : k * (b ^ 2 / μ) = k * b ^ 2 / μ := by ring
      rw [hka, hkb] at hkey
      set La := Real.log (1 + k * a ^ 2 / μ) with hLa
      set Lb := Real.log (1 + k * b ^ 2 / μ) with hLb
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hμ] at hkey
      have hlt : μ ^ 2 / b ^ 2 * Lb < μ ^ 2 / a ^ 2 * La := by
        have ha2 : 0 < a ^ 2 := pow_pos ha 2
        have hb2 : 0 < b ^ 2 := pow_pos hb 2
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hb2 ha2]
        have := mul_lt_mul_of_pos_left hkey (pow_pos hμ 2)
        calc μ ^ 2 * Lb * a ^ 2 = μ ^ 2 * (a ^ 2 * Lb) := by ring
          _ < μ ^ 2 * (b ^ 2 * La) := this
          _ = μ ^ 2 * La * b ^ 2 := by ring
      have := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
      simp only [neg_mul] at this ⊢
      linarith
    · -- `μ² / σ² → ∞` as `σ → 0⁺`, and `(1 + kμ / x) ^ x → e^{kμ}` as `x → ∞`.
      have hsq : Tendsto (fun σ : ℝ => σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have : Tendsto (fun σ : ℝ => σ ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          exact pow_pos hσ 2
      have hx : Tendsto (fun σ : ℝ => μ ^ 2 / σ ^ 2) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using
          (hsq.inv_tendsto_nhdsGT_zero).const_mul_atTop (pow_pos hμ 2)
      have hH := (Real.tendsto_one_add_div_rpow_exp (k * μ)).comp hx
      have hinv := hH.inv₀ (Real.exp_pos _).ne'
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rw [← Real.exp_neg] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ : 0 < σ := hσ
      simp only [Function.comp_apply]
      have hb : k * μ / (μ ^ 2 / σ ^ 2) = k * σ ^ 2 / μ := by
        field_simp
      rw [hb, Real.rpow_neg (by positivity)]

end Domains.Biology.Biophysics.MaximalOxygenExtraction

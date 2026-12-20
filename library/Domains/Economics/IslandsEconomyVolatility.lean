/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw

/-!
# GDP volatility in an islands economy

In an islands economy, firm $i$ has a positive size and grows by $\sigma_i \ge 0$ times an
uncorrelated shock of mean $0$ and variance $1$, and GDP is the sum of the sizes. The standard
deviation of GDP growth is $\bigl(\sum_i \sigma_i^2 (S_i/Y)^2\bigr)^{1/2}$, and when the sizes are
positive, identically distributed, pairwise independent and of finite variance, the Herfindahl root
$h_N$ of the first $N$ satisfies $\sqrt N\,h_N \to E[S^2]^{1/2}/E[S]$ almost surely.

## Main results

* `Domains.Economics.IslandsEconomyVolatility.gdp_volatility_islands_economy`: the standard
  deviation of GDP growth, and the almost sure limit of $\sqrt N \, h_N$.
-/

namespace Domains.Economics.IslandsEconomyVolatility

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open scoped Topology

/-- **GDP volatility in an islands economy.** Let $(\Omega, P)$ be a probability space.

1. Let firms $i = 1, \dots, N$ have year-$t$ sizes $S_{it} > 0$, and let the year-$(t+1)$ sizes
   $S_{i,t+1}$ be random variables with
   $\frac{S_{i,t+1} - S_{it}}{S_{it}} = \sigma_i \varepsilon_{i,t+1}$, where $\sigma_i \ge 0$
   and the shocks $\varepsilon_{i,t+1}$ are square-integrable, uncorrelated, with mean $0$ and
   variance $1$. Let $Y_t = \sum_i S_{it}$ and $Y_{t+1} = \sum_i S_{i,t+1}$. Then GDP growth
   $(Y_{t+1} - Y_t)/Y_t$ has standard deviation
   $\sigma_{GDP} = \bigl(\sum_{i=1}^N \sigma_i^2 (S_{it}/Y_t)^2\bigr)^{1/2}$, and if all
   $\sigma_i = \sigma$ then $\sigma_{GDP} = \sigma h$ with
   $h = \bigl(\sum_i (S_{it}/Y_t)^2\bigr)^{1/2}$.
2. Let the sizes $S_1, S_2, \dots$ be positive, pairwise independent and identically distributed,
   with $E[S_1^2] < \infty$, and let
   $h_N = \bigl(\sum_{i \le N} (S_i / \sum_{j \le N} S_j)^2\bigr)^{1/2}$
   be the Herfindahl root of the first $N$. Then, almost surely,
   $\sqrt N \, h_N \to E[S_1^2]^{1/2}/E[S_1]$, and for every $\sigma$,
   $\sigma h_N \sim \frac{E[S_1^2]^{1/2}}{E[S_1]} \frac{\sigma}{\sqrt N}$ as $N \to \infty$.

The year-$t$ sizes are fixed numbers: part 1 is the statement conditional on them. The mean of the
shocks is the page's standing assumption; it is kept to match the page, and the proof does not use
it. Pairwise independence is weaker than the page's i.i.d. assumption. With no firms ($N = 0$),
$Y_t = 0$ and both sides of part 1 are $0$, reading $x/0$ as $0$; for $\sigma = 0$ both sides of the
equivalence in part 2 vanish.

Source: Derived here from the [GDP volatility in an islands economy](https://github.com/facebookresearch/atlas-lean/blob/be34b1e35bb878c8445f6611c6e861bc41bf6a96/graph/roadmap/Economics/general-equilibrium/production-networks/granular-origins-of-aggregate-fluctuations/gdp-volatility-in-an-islands-economy.md), which credits [X. Gabaix, *The granular origins of aggregate fluctuations* (Section 2.1,
equations (1)–(5), and Section 2.2, Proposition 1 with equation (6). Locators are to NBER Working
Paper 15286 (August 2009), with page numbers as printed; the published numbering was not checked.
Pages 6–7)][gabaix2011granular] (not read; unverified). -/
public theorem gdp_volatility_islands_economy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (∀ (N : ℕ) (S σ : Fin N → ℝ) (ε S' : Fin N → Ω → ℝ), (∀ i, 0 < S i) → (∀ i, 0 ≤ σ i) →
      (∀ i, MemLp (ε i) 2 P) → (∀ i, ∫ ω, ε i ω ∂P = 0) → (∀ i, Var[ε i; P] = 1) →
      (∀ i j, i ≠ j → cov[ε i, ε j; P] = 0) →
      (∀ i ω, (S' i ω - S i) / S i = σ i * ε i ω) →
      Real.sqrt Var[fun ω => (∑ i, S' i ω - ∑ i, S i) / ∑ i, S i; P] =
          Real.sqrt (∑ i, σ i ^ 2 * (S i / ∑ j, S j) ^ 2) ∧
        ∀ s, (∀ i, σ i = s) → Real.sqrt Var[fun ω => (∑ i, S' i ω - ∑ i, S i) / ∑ i, S i; P] =
          s * Real.sqrt (∑ i, (S i / ∑ j, S j) ^ 2)) ∧
    ∀ Z : ℕ → Ω → ℝ, (∀ i ω, 0 < Z i ω) → MemLp (Z 0) 2 P →
      Pairwise (fun i j => IndepFun (Z i) (Z j) P) → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
      ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ => Real.sqrt N *
            Real.sqrt (∑ i ∈ range N, (Z i ω / ∑ j ∈ range N, Z j ω) ^ 2)) atTop
          (𝓝 (Real.sqrt (∫ ω, Z 0 ω ^ 2 ∂P) / ∫ ω, Z 0 ω ∂P)) ∧
        ∀ s : ℝ, (fun N : ℕ => s * Real.sqrt (∑ i ∈ range N, (Z i ω / ∑ j ∈ range N, Z j ω) ^ 2))
          ~[atTop] fun N : ℕ =>
            Real.sqrt (∫ ω, Z 0 ω ^ 2 ∂P) / (∫ ω, Z 0 ω ∂P) * s / Real.sqrt N := by
  refine ⟨fun N S σ ε S' hS hσ hε _hmean hvar hcov hgrowth => ?_, fun Z hZ hZ2 hind hid => ?_⟩
  · -- Part 1: GDP growth is the weighted sum `∑ aᵢ εᵢ` with `aᵢ = σᵢ Sᵢ / Y`.
    set Y := ∑ i, S i with hY
    set a : Fin N → ℝ := fun i => σ i * (S i / Y) with ha
    have hg : (fun ω => (∑ i, S' i ω - ∑ i, S i) / ∑ i, S i) = fun ω => ∑ i, a i * ε i ω := by
      funext ω
      have hS' : ∀ i, S' i ω - S i = S i * (σ i * ε i ω) := fun i => by
        have := hgrowth i ω
        rw [div_eq_iff (hS i).ne'] at this
        linarith
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hS' i, ha]
      ring
    have hvarg : Var[fun ω => (∑ i, S' i ω - ∑ i, S i) / ∑ i, S i; P] = ∑ i, a i ^ 2 := by
      rw [hg, variance_fun_sum (X := fun i ω => a i * ε i ω) fun i => (hε i).const_mul (a i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_self (hε i).aemeasurable, hvar i]
        ring
      · intro j _ hji
        rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j (Ne.symm hji)]
        ring
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hsum : ∑ i, a i ^ 2 = ∑ i, σ i ^ 2 * (S i / Y) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [ha]; ring
    refine ⟨by rw [hvarg, hsum], fun s hs => ?_⟩
    rw [hvarg, hsum]
    simp only [hs]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg s)]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hs0 : 0 ≤ s := hs ⟨0, hN⟩ ▸ hσ ⟨0, hN⟩
      rw [Real.sqrt_sq hs0]
  · -- Part 2: the strong law for `S` and `S²`.
    have hZi : Integrable (Z 0) P := hZ2.integrable one_le_two
    have hZsq : Integrable (fun ω => Z 0 ω ^ 2) P := hZ2.integrable_sq
    have hmeas : ∀ i, AEMeasurable (Z i) P := fun i => (hid i).aemeasurable_fst
    have hlaw1 := strong_law_ae Z hZi hind hid
    have hlaw2 := strong_law_ae (fun i ω => Z i ω ^ 2) hZsq
      (fun i j hij => (hind hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
      (fun i => (hid i).comp (measurable_id.pow_const 2))
    have hmean : 0 < ∫ ω, Z 0 ω ∂P := by
      have := integral_pos_iff_support_of_nonneg (fun ω => (hZ 0 ω).le) hZi
      have hsupp : Function.support (Z 0) = Set.univ :=
        Set.eq_univ_of_forall fun ω => Function.mem_support.mpr (hZ 0 ω).ne'
      rw [this, hsupp, measure_univ]
      exact one_pos
    filter_upwards [hlaw1, hlaw2] with ω h1 h2
    simp only [smul_eq_mul] at h1 h2
    -- `√N h_N` is eventually `√(N⁻¹ ∑ S²) / (N⁻¹ ∑ S)`.
    have heq : ∀ᶠ N : ℕ in atTop, Real.sqrt N *
        Real.sqrt (∑ i ∈ range N, (Z i ω / ∑ j ∈ range N, Z j ω) ^ 2) =
        Real.sqrt ((N : ℝ)⁻¹ * ∑ i ∈ range N, Z i ω ^ 2) / ((N : ℝ)⁻¹ * ∑ i ∈ range N, Z i ω) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hY : 0 < ∑ j ∈ range N, Z j ω :=
        Finset.sum_pos (fun j _ => hZ j ω) (Finset.nonempty_range_iff.mpr (by omega))
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
      have h2nn : 0 ≤ ∑ i ∈ range N, Z i ω ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      simp_rw [div_pow]
      rw [← Finset.sum_div, Real.sqrt_div h2nn, Real.sqrt_sq hY.le,
        Real.sqrt_mul (inv_nonneg.mpr hNpos.le), Real.sqrt_inv]
      have hY0 := hY.ne'
      set r := Real.sqrt (N : ℝ) with hr
      have hr0 : r ≠ 0 := hsqrt_pos.ne'
      rw [← hsq]
      field_simp
    have hlim : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) *
        Real.sqrt (∑ i ∈ range N, (Z i ω / ∑ j ∈ range N, Z j ω) ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ ω, Z 0 ω ^ 2 ∂P) / ∫ ω, Z 0 ω ∂P)) :=
      (h2.sqrt.div h1 hmean.ne').congr' (heq.mono fun N hN => hN.symm)
    refine ⟨hlim, fun s => ?_⟩
    rcases eq_or_ne s 0 with rfl | hs
    · simp only [zero_mul, mul_zero, zero_div]
      exact IsEquivalent.refl
    · refine isEquivalent_of_tendsto_one ?_
      have hc : Real.sqrt (∫ ω, Z 0 ω ^ 2 ∂P) / ∫ ω, Z 0 ω ∂P ≠ 0 := by
        refine div_ne_zero ?_ hmean.ne'
        refine (Real.sqrt_pos.mpr ?_).ne'
        have hsq_le : (∫ ω, Z 0 ω ∂P) ^ 2 ≤ ∫ ω, Z 0 ω ^ 2 ∂P := by
          have := variance_nonneg (Z 0) P
          rw [variance_eq_sub hZ2] at this
          simpa [sub_nonneg] using this
        nlinarith [sq_pos_of_pos hmean]
      have hconv := hlim.div_const (Real.sqrt (∫ ω, Z 0 ω ^ 2 ∂P) / ∫ ω, Z 0 ω ∂P)
      rw [div_self hc] at hconv
      refine hconv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
      simp only [Pi.div_apply]
      field_simp

end Domains.Economics.IslandsEconomyVolatility

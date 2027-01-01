/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationSFS
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Constants
import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Positivity
import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Crossing

/-!
# Almost-sure limits for the site frequency spectrum

For positive lifetime and mutation rates and supercritical offspring with
finite third moment, the normalized population, the spectrum and the mutation
burden have almost-sure limits on survival. The marked characteristic counts
mutations with a carrier count in a given set. Singletons give the spectrum,
and the positive integers give the burden. At first crossings the discounted
threshold and population have the same limit, even when a birth overshoots
the threshold.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

private noncomputable def countSites (a ν : ℝ) (ω : Noise) (H : Set ℕ) (t : ℝ) : ℝ :=
  ((∑ᶠ (v : Individual) (_ : IsBorn ω v ∧ cloneSize a ω t v ∈ H),
    mutationCount a ν ω t v : ℕ) : ℝ)

private theorem event_limits {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν)
    (hm : 1 < offspringMean u) (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (H : Set ℕ) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * popSize a ω t) atTop
        (𝓝 (martingaleLimit a u ω)) ∧
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * countSites a ν ω H t) atTop
        (𝓝 (ν * martingaleLimit a u ω * sizeIntegral a (growthRate a u) u H)) ∧
      Tendsto (fun N : ℕ ↦ countSites a ν ω H (hittingTime a ω N) / N) atTop
        (𝓝 (ν * sizeIntegral a (growthRate a u) u H)) := by
  have hr : 0 < growthRate a u := mul_pos ha (sub_pos.mpr hm)
  filter_upwards [local_births ha hm hk,
    (marked ha hν u H).real_limit ha hm hk (marked_step ha hν hm hk H),
    all_subtrees (prior_moment ha hν u).1, population_limit ha hm hk,
    positive_on_survival ha hm hk] with ω hf hχ hp hpop hpos hs
  have hw := hpos hs
  obtain ⟨hτ, hn⟩ := crossing_limit hr hw hf hpop.1
  have he (t : ℝ) : (marked ha hν u H).total a t ω = countSites a ν ω H t :=
    marked_total ha hν u H hf hp t
  simp_rw [he, coefficient_marked ha hν hr] at hχ
  rw [hpop.2]
  refine ⟨hpop.1, ?_, ?_⟩
  · rw [mul_right_comm ν]
    exact hχ
  · have h := (hχ.comp hτ).div hn hw.ne'
    rw [mul_div_cancel_right₀ _ hw.ne'] at h
    exact h.congr fun N ↦ mul_div_mul_left _ _ (exp_pos _).ne'

private theorem sizeIntegral_singleton (a r : ℝ) (u : PMF ℕ) (j : ℕ) :
    sizeIntegral a r u {j} = sfsConstant r (sizeProb a u) j := by
  simp only [sizeIntegral, sizeEvent, sfsConstant, sizeProb, neg_mul, Set.mem_singleton_iff]

private theorem sizeIntegral_positive (a r : ℝ) (u : PMF ℕ) :
    sizeIntegral a r u {k : ℕ | 0 < k} = burdenConstant r (sizeProb a u) := by
  have he (s : ℝ) : sizeEvent a u {k : ℕ | 0 < k} s = 1 - sizeProb a u s 0 := by
    have hm : Measurable (fun w ↦ popSize a w s) :=
      (measurable_population a).comp (measurable_const.prodMk measurable_id)
    have h : MeasurableSet {w | popSize a w s = 0} := measurableSet_eq_fun hm measurable_const
    rw [sizeEvent, show {w | popSize a w s ∈ {k : ℕ | 0 < k}} = {w | popSize a w s = 0}ᶜ by
      ext
      simp [Nat.pos_iff_ne_zero], probReal_compl_eq_one_sub h]
    rfl
  simp_rw [sizeIntegral, he, burdenConstant, neg_mul]

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits

namespace WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

/-- **Almost-sure limits of the site frequency spectrum at a fixed time and at a fixed size.**
Let `a > 0` be the rate of the exponential lifetimes, `ν > 0` the mutation rate and `u` an
offspring law with mean `m = offspringMean u > 1` and finite third moment (`∑_k k³ u_k`
summable), and let `λ = growthRate a u = a (m - 1)`. Then for `noiseLaw u`-almost every `ω`
that survives (`Survives a ω`):

1. `e^{-λ t} Z(t)` converges to `Y = martingaleLimit a u ω` as `t → ∞`;
2. for every `j ≥ 1`, `e^{-λ t} S_j(t) → ν Y c_j` as `t → ∞`, where
   `c_j = ∫_0^∞ e^{-λ s} p_j(s) ds` (`sfsConstant λ (sizeProb a u) j`);
3. for every `j ≥ 1`, `S_j(τ_N) / N → ν c_j` as `N → ∞`;
4. `e^{-λ t} M(t) → ν Y c_M` with `c_M = ∫_0^∞ e^{-λ s} (1 - p_0(s)) ds`
   (`burdenConstant λ (sizeProb a u)`);
5. `M(τ_N) / N → ν c_M`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 2.3 (the limit `Y`), Theorem 1, Eqs. (5) and (7), and Proposition 2,
Eqs. (9) and (10). -/
public theorem sfs_limits {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * popSize a ω t) atTop
          (𝓝 (martingaleLimit a u ω)) ∧
        (∀ j, 1 ≤ j → Tendsto (fun t ↦ exp (-(growthRate a u * t)) * sfs a ν ω t j) atTop
          (𝓝 (ν * martingaleLimit a u ω * sfsConstant (growthRate a u) (sizeProb a u) j))) ∧
        (∀ j, 1 ≤ j → Tendsto (fun N : ℕ ↦ (sfs a ν ω (hittingTime a ω N) j : ℝ) / N) atTop
          (𝓝 (ν * sfsConstant (growthRate a u) (sizeProb a u) j))) ∧
        Tendsto (fun t ↦ exp (-(growthRate a u * t)) * totalMutations a ν ω t) atTop
          (𝓝 (ν * martingaleLimit a u ω * burdenConstant (growthRate a u) (sizeProb a u))) ∧
        Tendsto (fun N : ℕ ↦ (totalMutations a ν ω (hittingTime a ω N) : ℝ) / N) atTop
          (𝓝 (ν * burdenConstant (growthRate a u) (sizeProb a u))) := by
  have h := Domains.Biology.CancerGenomics.PopulationSpectrumLimits.event_limits ha hν hm
    (Domains.Biology.CancerGenomics.PopulationSpectrumLimits.offspring_memLp h3)
  filter_upwards [h {k | 0 < k}, ae_all_iff.2 (fun j : ℕ ↦ h {j})] with ω hb hj hs
  simp_rw [Domains.Biology.CancerGenomics.PopulationSpectrumLimits.sizeIntegral_positive] at hb
  simp_rw [Domains.Biology.CancerGenomics.PopulationSpectrumLimits.sizeIntegral_singleton] at hj
  exact ⟨(hb hs).1, fun j _ ↦ (hj j hs).2.1, fun j _ ↦ (hj j hs).2.2,
    (hb hs).2.1, (hb hs).2.2⟩

end WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

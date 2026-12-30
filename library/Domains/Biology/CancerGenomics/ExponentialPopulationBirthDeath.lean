/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Constants
public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Hitting
public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.LimitLaw
import Mathlib.Tactic.Ring

/-!
# Explicit spectrum limits for the binary birth–death process

For positive rates and a supercritical binary law, almost every surviving
realization has a positive population limit and the stated real-time and
size-threshold limits for the mutation counts.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

private theorem mark_limits {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) (H : ℕ → Prop) (A : Noise → ℝ → ℕ)
    (hA : ∀ ω, Regular a ν ω → ∀ t, total a (markToll a ν H) t ω = A ω t) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * A ω t) atTop
        (𝓝 (coefficient a u (markToll a ν H) * martingaleLimit a u ω)) ∧
      Tendsto (fun n : ℕ ↦ (A ω (hittingTime a ω n) : ℝ) / n) atTop
        (𝓝 (coefficient a u (markToll a ν H))) := by
  have hr := growth_pos ha hu hlt
  filter_upwards [ae_regular ha hν hu, population_limit ha hu hlt, ae_positive_limit ha hu hlt,
    (isToll_markToll a ν H).real_limit (rightStep_markToll a ν H) ha hν hu hr]
    with ω hw hp hy hm hs
  simp only [scaled, hA ω hw, ← hp.1] at hm
  exact ⟨hm, hitting_ratio (A := fun t ↦ (A ω t : ℝ)) hw hr (hy hs) hp.2.2 hm⟩

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

namespace WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

/-- **Explicit limits for the birth–death process.** Let `a > 0` be the rate of the
exponential lifetimes, `ν > 0` the mutation rate and `u` a birth–death offspring law,
`u_0 + u_2 = 1` with `u_0 < u_2`; let `p = u_0 / u_2`, `q = 1 - p` and `λ = growthRate a u`.
Then:

1. the extinction probability `P(Ω_∞ᶜ)` under `noiseLaw u` is `p`;
2. conditioned on survival, `Y = martingaleLimit a u` has the exponential law of rate `q`
   (mean `1 / q`);
3. for `noiseLaw u`-almost every `ω` that survives and every `j ≥ 1`,
   `e^{-λ t} S_j(t) → (ν q Y / λ) ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` and
   `S_j(τ_N) / N → (ν q / λ) ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` (`bdSfsConstant p j`), while
   `e^{-λ t} M(t) → (ν Y / λ) ψ(p)` and `M(τ_N) / N → (ν / λ) ψ(p)`, with `ψ(0) = 1` and
   `ψ(p) = -q ln q / p` for `0 < p < 1` (`bdBurdenConstant p`).

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 2.2 (`p = u_0 / u_2`) and Corollary 1, Eqs. (13)–(17). -/
public theorem birthDeath_limits {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    (noiseLaw u).real {ω | ¬ Survives a ω} = (u 0).toReal / (u 2).toReal ∧
      HasLaw (martingaleLimit a u)
        (expMeasure (1 - (u 0).toReal / (u 2).toReal)) (noiseLaw u)[|{ω | Survives a ω}] ∧
      ∀ᵐ ω ∂noiseLaw u, Survives a ω →
        (∀ j, 1 ≤ j →
          Tendsto (fun t ↦ exp (-(growthRate a u * t)) * sfs a ν ω t j) atTop
            (𝓝 (ν * (1 - (u 0).toReal / (u 2).toReal) * martingaleLimit a u ω /
              growthRate a u * bdSfsConstant ((u 0).toReal / (u 2).toReal) j)) ∧
          Tendsto (fun N : ℕ ↦ (sfs a ν ω (hittingTime a ω N) j : ℝ) / N) atTop
            (𝓝 (ν * (1 - (u 0).toReal / (u 2).toReal) / growthRate a u *
              bdSfsConstant ((u 0).toReal / (u 2).toReal) j))) ∧
        Tendsto (fun t ↦ exp (-(growthRate a u * t)) * totalMutations a ν ω t) atTop
          (𝓝 (ν * martingaleLimit a u ω / growthRate a u *
            bdBurdenConstant ((u 0).toReal / (u 2).toReal))) ∧
        Tendsto (fun N : ℕ ↦ (totalMutations a ν ω (hittingTime a ω N) : ℝ) / N) atTop
          (𝓝 (ν / growthRate a u * bdBurdenConstant ((u 0).toReal / (u 2).toReal))) := by
  refine ⟨Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.extinction ha hu hlt,
    Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.conditional_law ha hu hlt, ?_⟩
  have hm := Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.mark_limits
    ha hν hu hlt
  have hs := ae_all_iff.mpr fun j : ℕ ↦ hm (· = j) (fun ω t ↦ sfs a ν ω t j)
    (fun _ hw t ↦ Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.total_markToll
      hw hν t (· = j))
  have hb := hm (0 < ·) (totalMutations a ν)
    (fun _ hw t ↦ Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.total_markToll
      hw hν t (0 < ·))
  filter_upwards [hs, hb] with ω hS hM hω
  constructor
  · intro j hj
    have he := hS j hω
    rw [Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.spectrum_coefficient
      ha hν hu hlt hj] at he
    refine ⟨?_, he.2⟩
    convert he.1 using 2
    ring
  · have he := hM hω
    rw [Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.burden_coefficient
      ha hν hu hlt] at he
    refine ⟨?_, he.2⟩
    convert he.1 using 2
    ring

end WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

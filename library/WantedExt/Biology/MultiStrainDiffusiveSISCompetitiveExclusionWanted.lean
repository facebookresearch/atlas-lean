/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted

/-!
# Competitive exclusion in the multi-strain diffusive SIS model

The competitive exclusion statement of Lou and Salako for the multi-strain diffusive SIS model,
together with its spatially homogeneous counterpart.
-/

@[expose] public section

namespace WantedExt.Biology.MultiStrainDiffusiveSISCompetitiveExclusionWanted

open MeasureTheory Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open WantedExt.Biology.MultiStrainDiffusiveSISThresholdWanted

/-- A positive solution `(S, I_1, …, I_k)` of the spatially homogeneous multi-strain SIS system
with constant transmission and recovery rates `β_i` and `γ_i`:
`S' = Σ_i γ_i I_i − S Σ_i β_i I_i / (S + Σ_j I_j)` and
`I_i' = β_i S I_i / (S + Σ_j I_j) − γ_i I_i` for `t > 0`, with every component continuous and
strictly positive on `[0, ∞)`.

Source: Y. Lou and R. B. Salako, *Control strategies for a multi-strain epidemic model*,
Bull. Math. Biol. 84 (2022), 10, system (1) without diffusion and with constant rates, as in
the discussion of equation (4), https://doi.org/10.1007/s11538-021-00957-6. -/
def IsPositiveHomogeneousSolution {k : ℕ} (β γ : Fin k → ℝ)
    (S : ℝ → ℝ) (I : Fin k → ℝ → ℝ) : Prop :=
  ContinuousOn S (Set.Ici 0) ∧ (∀ i, ContinuousOn (I i) (Set.Ici 0)) ∧
  (∀ t, 0 ≤ t → 0 < S t ∧ ∀ i, 0 < I i t) ∧
  ∀ t, 0 < t →
    HasDerivAt S ((∑ i, γ i * I i t) - S t * (∑ i, β i * I i t) / (S t + ∑ j, I j t)) t ∧
    ∀ i, HasDerivAt (I i) (β i * S t * I i t / (S t + ∑ j, I j t) - γ i * I i t) t

/-- **Competitive exclusion in the multi-strain diffusive SIS model.** The statement has two
parts.

*Diffusive model.* Let `Ω` be a bounded, connected, nonempty open domain in positive dimension
with smooth boundary and outer normal `ν`. Take `k ≥ 2` strains with a common infected
diffusion rate `d > 0`, a susceptible diffusion rate `dS > 0`, positive Hölder transmission and
recovery rates `β_i` and `γ_i`, and total population `N > 0`, and suppose that the basic
reproduction number `R₀` (`overallReproductionNumber`, the largest single-strain reproduction
number) exceeds one. Fix a strain `i₁` (strain 1 in the source). For every classical solution
whose initial susceptible profile and each initial infected profile are nonnegative and not
identically zero on the closed domain, the uniform norm on the closed domain of every other
strain `I_i`, `i ≠ i₁`, tends to `0` as `t → ∞` in each of the following cases:

1. every transmission rate agrees with `β_{i₁}` on the closed domain, and `γ_{i₁} < γ_i` at
   every point of the closed domain for every `i ≠ i₁`;
2. every recovery rate agrees with `γ_{i₁}` on the closed domain, and `β_i < β_{i₁}` at every
   point of the closed domain for every `i ≠ i₁`;
3. on the closed domain `β_i = β̂_i g` and `γ_i = γ̂_i h` for positive constants `β̂_i`, `γ̂_i`
   and positive Hölder functions `g`, `h`, with `β̂_i ≤ β̂_{i₁}` and
   `β̂_i / γ̂_i < β̂_{i₁} / γ̂_{i₁}` for every `i ≠ i₁`.

Without the hypotheses of the three cases, if moreover `dS = d` and each ratio `β_i / γ_i`
equals a constant `R_i` on the closed domain,
with `R_i < R_{i₁}` for every `i ≠ i₁`, then, in the uniform norm on the closed domain,
`S(t) → N / (|Ω| R_{i₁})`, `I_{i₁}(t) → (N / |Ω|) (1 − 1 / R_{i₁})` and `I_i(t) → 0` for every
`i ≠ i₁`, where `|Ω|` is the volume of `Ω`.

*Spatially homogeneous model.* With constant positive rates `β_i`, `γ_i` and
`R_i = β_i / γ_i`, every positive solution of the system without diffusion satisfies
`I_i(t) = I_i(0) (I_j(t) / I_j(0))^(β_i / β_j) exp((1 / R_j − 1 / R_i) β_i t)` for all `t > 0`
and all strains `i`, `j`, and `I_i(t) → 0` as `t → ∞` whenever `R_i < R_j`.

Source: Y. Lou and R. B. Salako, *Control strategies for a multi-strain epidemic model*,
Bull. Math. Biol. 84 (2022), 10, Theorem 2.2, equation (4) and the remark after it,
https://doi.org/10.1007/s11538-021-00957-6. The source states equation (4) without proof,
citing H. J. Bremermann and H. R. Thieme, *A competitive exclusion principle for pathogen
virulence*, J. Math. Biol. 27 (1989), 179–190, https://doi.org/10.1007/BF00276102. -/
theorem_wanted competitive_exclusion :
    (∀ {n k : ℕ}, 0 < n → 2 ≤ k →
      ∀ (Ω : Set (E n)) (ν : E n → E n), IsOpen Ω → Bornology.IsBounded Ω →
      IsConnected Ω → Ω.Nonempty → HasSmoothBoundaryAndNormal Ω ν →
      ∀ (dS d : ℝ) (β γ : Fin k → E n → ℝ), 0 < dS → 0 < d →
      (∀ i, PositiveHolderRate Ω (β i)) → (∀ i, PositiveHolderRate Ω (γ i)) →
      ∀ N : ℝ, 0 < N → 1 < overallReproductionNumber Ω (fun _ => d) β γ →
      ∀ (i₁ : Fin k) (S : ℝ → E n → ℝ) (I : Fin k → ℝ → E n → ℝ),
      IsClassicalSolution Ω ν dS (fun _ => d) β γ N S I → PositiveInitialData Ω S I →
      ((∀ i, Set.EqOn (β i) (β i₁) (closure Ω)) →
          (∀ i ≠ i₁, ∀ x ∈ closure Ω, γ i₁ x < γ i x) →
          ∀ i ≠ i₁, Tendsto (fun t => spatialSupNorm Ω (I i t)) atTop (𝓝 0)) ∧
      ((∀ i, Set.EqOn (γ i) (γ i₁) (closure Ω)) →
          (∀ i ≠ i₁, ∀ x ∈ closure Ω, β i x < β i₁ x) →
          ∀ i ≠ i₁, Tendsto (fun t => spatialSupNorm Ω (I i t)) atTop (𝓝 0)) ∧
      (∀ (βhat γhat : Fin k → ℝ) (g h : E n → ℝ), (∀ i, 0 < βhat i ∧ 0 < γhat i) →
          PositiveHolderRate Ω g → PositiveHolderRate Ω h →
          (∀ i, ∀ x ∈ closure Ω, β i x = βhat i * g x ∧ γ i x = γhat i * h x) →
          (∀ j ≠ i₁, βhat j ≤ βhat i₁) → (∀ j ≠ i₁, βhat j / γhat j < βhat i₁ / γhat i₁) →
          ∀ i ≠ i₁, Tendsto (fun t => spatialSupNorm Ω (I i t)) atTop (𝓝 0)) ∧
      (dS = d → ∀ R : Fin k → ℝ, (∀ i, ∀ x ∈ closure Ω, β i x / γ i x = R i) →
          (∀ j ≠ i₁, R j < R i₁) →
          Tendsto (fun t => spatialSupNorm Ω
            (fun x => S t x - N / ((volume Ω).toReal * R i₁))) atTop (𝓝 0) ∧
          Tendsto (fun t => spatialSupNorm Ω
            (fun x => I i₁ t x - N / (volume Ω).toReal * (1 - 1 / R i₁))) atTop (𝓝 0) ∧
          ∀ i ≠ i₁, Tendsto (fun t => spatialSupNorm Ω (I i t)) atTop (𝓝 0))) ∧
    (∀ {k : ℕ} (β γ : Fin k → ℝ) (S : ℝ → ℝ) (I : Fin k → ℝ → ℝ),
      (∀ i, 0 < β i ∧ 0 < γ i) → IsPositiveHomogeneousSolution β γ S I →
      (∀ t, 0 < t → ∀ i j, I i t =
          I i 0 * (I j t / I j 0) ^ (β i / β j) *
            Real.exp ((1 / (β j / γ j) - 1 / (β i / γ i)) * β i * t)) ∧
      ∀ i j, β i / γ i < β j / γ j → Tendsto (I i) atTop (𝓝 0))

end WantedExt.Biology.MultiStrainDiffusiveSISCompetitiveExclusionWanted

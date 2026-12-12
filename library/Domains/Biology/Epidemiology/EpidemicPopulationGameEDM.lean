/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EpidemicPopulationGameEDM.Model
public import MathlibExt.GameTheory.ImpartialPairwiseComparison
import Domains.Biology.Epidemiology.EpidemicPopulationGameEDM.Convergence

/-!
# A dynamic payoff mechanism steering the SIRS epidemic population game to the optimal endemic
equilibrium

A population chooses among `n` strategies with transmission levels `β i` and intrinsic costs
`c i`, revises its strategies by the mean dynamic of a revision protocol, and drives a normalized
SIRS model through the transmission rate `𝓑 = β ⬝ᵥ x`. A planner pays the reward `r = q β + r*`,
where `q` follows `q̇ = (Î - I) + η (log I - log Î) + υ² (β* - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R)`.
For admissible data (strictly increasing levels, strictly decreasing costs, a convexity condition,
`0 < c* < c̃ 0` and `ρ* > 0`) with `σ, γ, ω, υ > 0` and `σ < β 0`, and for a protocol with rates in
`[0, T̄]` that is Nash stationary, `δ`-passive and satisfies (10d), such as an impartial pairwise
comparison protocol with non-decreasing Lipschitz rates, the population settles at the optimal
endemic transmission rate `β*` allowed by the cost budget `c*`, and the epidemic at the
corresponding endemic state.

## Main results

* `convergence_to_optimal_endemic_equilibrium`: for admissible data with `σ, γ, ω, υ > 0` and
  `σ < β 0`, the unique minimizer of the optimal endemic transmission rate; the set `𝔔*`; for
  every protocol with rates in `[0, T̄]` on the simplex that is Nash stationary, `δ`-passive and
  satisfies (10d), global asymptotic stability of `𝔼* = {(I*, R*, x*)} × 𝔔*` in the sense of the
  source's Definition 6 and, for every solution with `I(0) > 0`, the limits of `(I, R, x)` and
  `𝓑`, the distance of `q` to `𝔔*`, and the eventual bound on the average reward `x ⬝ᵥ r`; and the
  source's Remark 4 in corrected form: impartial pairwise comparison protocols whose switching
  rates vanish at `0`, are positive on `(0, ∞)`, are bounded by `T̄` there, are non-decreasing
  there and are Lipschitz, Smith's included, satisfy these conditions.

## References

* N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*,
  Automatica 153 (2023), 111016; arXiv:2201.10529, Sections 1 and 3, Theorem 1 and Appendix A.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel
open MathlibExt.GameTheory.ImpartialPairwiseComparison

variable {n : ℕ} [NeZero n]

/-- **Dynamic payoffs steer an SIRS epidemic population game to the optimal endemic equilibrium.**
Let the data of the game be admissible (`Data.IsAdmissible`: `β 0 < ⋯ < β ⊤`, `c 0 > ⋯ > c ⊤`, the
convexity condition for consecutive strategies, `0 < c* < c̃ 0` and `ρ* > 0`), with `σ, γ, ω, υ > 0`
and `σ < β 0`. Then:

1. the optimal endemic transmission rate `β* = β ⬝ᵥ x*` has exactly one minimizer, `x*`;
2. `𝔔* = {0}` in Case I, and `𝔔* = [-ρ* / (β* - β 0), ρ* / (β ⊤ - β*)]` in Case II
   (`c* = c̃ i` for some `i`);
3. for every revision protocol `T` with values in `[0, T̄]` on the simplex that is Nash stationary,
   `δ`-passive with a storage function `S` and a dissipation function `𝒫` (`IsDeltaPassive`:
   (10a)–(10c), with `𝒫` Lipschitz on bounded sets of payoffs), and satisfies
   `𝒫(x, α p) ≥ 𝒫(x, p)` for `α ≥ 1` (10d):
   * `𝔼* = {(I*, R*, x*)} × 𝔔*` is globally asymptotically stable in the sense of the source's
     Definition 6 (`Data.IsAttractingZeroSet`): at the states with `I > 0` and `x` in the simplex
     it is the zero set of the Lyapunov function `L`, and every solution with `I(0) > 0` has a
     cluster point as `t → ∞`, all of whose cluster points lie in `𝔼*`;
   * every solution with `I(0) > 0` has `(I, R, x)(t) → (I*, R*, x*)`, `dist(q(t), 𝔔*) → 0` and
     `𝓑(t) → β*`, and for the reward `r = q β + r*` and every `ε > 0`, eventually
     `x(t) ⬝ᵥ r(t) ≤ c* + ε` in Case I and `x(t) ⬝ᵥ r(t) ≤ c* + ρ* β* / (β ⊤ - β*) + ε` in
     Case II;
4. every impartial pairwise comparison protocol whose switching rates `φ j` vanish at `0`, are
   positive on `(0, ∞)`, take values in `[0, T̄]` there, are non-decreasing there and are Lipschitz
   (`IsIPCRates`; Smith's protocol by `isIPCRates_smith`) satisfies the conditions of item 3, with
   the storage and dissipation functions `ipcStorage φ` and `ipcDissipation φ`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 2 and Remark 3 (item 1),
Theorem 1 with Definition 6 (items 2 and 3) and the text after Theorem 1 (the consequences in
item 3), with the proof in Appendix A, and Remark 4 with Remark 6 (item 4). The source takes
`ρ*` valid (Section 3.2.1: `ρ* ≥ max {β ⊤ - β*, β* - β 0}` in Case II), a Lipschitz protocol,
`𝒫` Lipschitz on all of `𝕏 × ℝⁿ` (Assumption 2), initial states in the state space (15)
(`I(0) ∈ (0, 1]` and `R(0) ∈ [0, 1 - I(0)]`), the variables `(𝓑 I, 𝓑 R, x, q)`, and the
accumulation points of `{𝒴(t) | t ≥ 0}`. Not stated in the cited source: dropping the validity
condition on `ρ*`, the Lipschitz condition on the protocol and the conditions `I(0) ≤ 1` and on
`R(0)`; asking for `𝒫` Lipschitz only on bounded sets of payoffs, without which item 4 fails;
Lipschitz switching rates in item 4; the reading of (10a) with a derivative of `S` within
`𝕏 × ℝⁿ`; requiring `x(t)` to stay in the simplex; and reading accumulation points as cluster
points as `t → ∞`. -/
theorem convergence_to_optimal_endemic_equilibrium (D : Data n) (hD : D.IsAdmissible)
    (hσ : 0 < D.σ) (hγ : 0 < D.γ) (hω : 0 < D.ω) (hσβ : D.σ < D.β 0) (hυ : 0 < D.υ) :
    ((∃! y, D.IsOptimal y) ∧ D.IsOptimal D.xstar) ∧
      (¬ D.IsCaseII → D.Qstar = {0}) ∧
      (D.IsCaseII →
        D.Qstar = Icc (-(D.ρ / (D.betaStar - D.β 0))) (D.ρ / (D.β ⊤ - D.betaStar))) ∧
      (∀ (T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ) (Tbar : ℝ)
        (S P : (Fin n → ℝ) × (Fin n → ℝ) → ℝ),
        (∀ y ∈ simplex n, ∀ p i j, 0 ≤ T y p i j ∧ T y p i j ≤ Tbar) →
        IsNashStationary T → IsDeltaPassive T S P →
        (∀ y ∈ simplex n, ∀ p, ∀ α : ℝ, 1 ≤ α → P (y, p) ≤ P (y, α • p)) →
        D.IsAttractingZeroSet T S D.equilibriumSet ∧
          ∀ (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ), IsSolution D T I R q x → 0 < I 0 →
            Tendsto (fun t => (I t, R t, x t)) atTop (𝓝 (D.Istar, D.Rstar, D.xstar)) ∧
            Tendsto (fun t => Metric.infDist (q t) D.Qstar) atTop (𝓝 0) ∧
            Tendsto (fun t => D.β ⬝ᵥ x t) atTop (𝓝 D.betaStar) ∧
            (¬ D.IsCaseII → ∀ ε > 0, ∀ᶠ t in atTop,
              x t ⬝ᵥ (q t • D.β + D.rstar) ≤ D.cstar + ε) ∧
            (D.IsCaseII → ∀ ε > 0, ∀ᶠ t in atTop, x t ⬝ᵥ (q t • D.β + D.rstar) ≤
              D.cstar + D.ρ * D.betaStar / (D.β ⊤ - D.betaStar) + ε)) ∧
      ∀ (φ : Fin n → ℝ → ℝ) (Tbar : ℝ), IsIPCRates φ Tbar →
        (∀ y ∈ simplex n, ∀ p i j,
          0 ≤ ipcProtocol φ y p i j ∧ ipcProtocol φ y p i j ≤ Tbar) ∧
        IsNashStationary (ipcProtocol φ) ∧
        IsDeltaPassive (ipcProtocol φ) (ipcStorage φ) (ipcDissipation φ) ∧
        ∀ y ∈ simplex n, ∀ p, ∀ α : ℝ, 1 ≤ α →
          ipcDissipation φ (y, p) ≤ ipcDissipation φ (y, α • p) := by
  refine ⟨⟨D.exists_unique_isOptimal hD.strictMono_β hD.strictAnti_c hD.convex hD.cstar_pos
    hD.cstar_lt, D.isOptimal_xstar hD⟩, fun hI => ?_, fun hII => ?_,
    fun T Tbar S P hT hNS hS h10d => ⟨⟨fun y hy1 hyx =>
      (D.lyapunov_eq_zero_iff hD hσ hγ hω hσβ hυ hNS hS hy1 hyx).symm,
      fun I R q x hsol hI0 => ?_⟩, fun I R q x hsol hI0 => ?_⟩,
    fun φ Tbar hφ => ipcProtocol_conditions hφ⟩
  · simp [Data.Qstar, Data.qUpper, Data.qLower, hI]
  · simp [Data.Qstar, Data.qUpper, Data.qLower, hII]
  · obtain ⟨h1, h2, -⟩ := convergence_of_isSolution hD hσ hγ hω hσβ hυ hT hNS hS h10d hsol hI0
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, h3, h4, h5, h6⟩ :=
      convergence_of_isSolution hD hσ hγ hω hσβ hυ hT hNS hS h10d hsol hI0
    refine ⟨h3, h4, h5, fun hI ε hε => ?_, fun hII ε hε => ?_⟩
    · have := h6 ε hε
      simpa [Data.qUpper, hI] using this
    · have := h6 ε hε
      simp only [Data.qUpper, hII, ite_true] at this
      rwa [div_mul_eq_mul_div] at this

end Domains.Biology.Epidemiology.EpidemicPopulationGameEDM

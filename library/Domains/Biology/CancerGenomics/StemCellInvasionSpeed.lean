/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellSlowManifold
import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Sandwich

/-!
# Convergence of cancer stem cell invasion to the minimal front

Shyntar, Patel, Rhodes, Enderling and Hillen reduce their cancer stem cell model to the scalar
equation `u_τ = d u_xx + f(u)` on the slow manifold, with `f(u) = F(u + v_α(u)) u`
(`Domains.Biology.CancerGenomics.StemCellSlowManifold.reaction`), and show (Theorem 1) that
invasion initial data converge to a travelling front of minimal speed
`σ*(α) = 2 √(d min(α, 1))` (`invasionSpeed`). The Fisher–KPP structure of `f`
(`reaction_fisherKPP`), the linear determinacy condition `f(u) ≤ f'(0) u` (`reaction_le_mul`), the
formula for `σ*` and its dependence on `α` (`invasionSpeed_eq`, `invasionSpeed_paradox`), and the
absence of fronts with `σ² < 4 d f'(0)` (`not_isTravellingFront_of_sq_lt`) need no PDE theory.
The existence of fronts at every speed `σ ≥ σ*` and the convergence of solutions rest on
parabolic theory: `invasion_converges_to_minimal_front`.

## References

* A. Shyntar, A. Patel, M. Rhodes, H. Enderling and T. Hillen, "The tumor invasion paradox in
  cancer stem cell-driven solid tumors", Bulletin of Mathematical Biology 84(12) (2022), 139,
  <https://doi.org/10.1007/s11538-022-01086-4>, open access as PMC9613767: Definition 2,
  Theorem 1 and its proof.
-/

open Set Filter Topology
open Domains.Biology.CancerGenomics.StemCellSlowManifold
open Domains.Biology.CancerGenomics.StemCellInvasionSpeed

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted

/-- **Invasion paradox on the cancer stem cell slow manifold** (Shyntar et al., Theorem 1). Let
`F` be a volume-limitation function (`VolumeLimitation`: `F(0) = 1`, `F = 0` on `[1, ∞)`,
`F' < 0` on `[0, 1]`) that is moreover continuously differentiable on `[0, 1]`, let `α > 0` be the
tumour-cell death rate and `d > 0` the stem-cell motility, and let `f(u) = F(u + v_α(u)) u` be the
reaction term of the reduced equation `u_τ = d u_xx + f(u)` on the slow manifold. Write
`σ* = 2 √(d min(α, 1))` (`invasionSpeed d α`), that is `2 √(d α)` for `α < 1` and `2 √d` for
`α ≥ 1`. Then:

1. **Minimal front speed.** A travelling front `u(x, τ) = φ(x - σ τ)` with `0 < φ < 1`,
   `φ(-∞) = 1` and `φ(∞) = 0` (`IsTravellingFront`) exists exactly for `σ ≥ σ*`.
2. **Convergence to the minimal front.** Every classical solution `u` with values in `[0, 1]`
   (`IsReducedSolution`) whose initial data `u₀` are invasion data (`IsInvasionData`: continuous,
   nonincreasing, `u₀(-∞) = 1`, `u₀ = 0` to the right of some `x*`) converges in shape to a front
   `φ` of the minimal speed `σ*`: there is a position `m(τ)` with `m(τ) / τ → σ*` such that
   `u(x + m(τ), τ) → φ(x)` uniformly in `x ∈ ℝ` as `τ → ∞`.

So the invasion speed `σ*` increases with `α` up to `α = 1` and is constant beyond it
(`invasionSpeed_paradox`). Item 2 is the sense given here to "converges to a travelling wave
with minimum wave speed" in Theorem 1 of Shyntar et al., who derive the minimal speed
`2 √(d f'(0))` from the linear determinacy condition `f(u) ≤ f'(0) u`,
`f'(0) = F(v*_α) = min(α, 1)`. The continuity of `F'` on `[0, 1]` is a regularity hypothesis
added for the parabolic theory behind both statements; assumption A3 of Shyntar et al. asks for
differentiability with `F' < 0`. The nonexistence of fronts with `σ² < 4 d f'(0)` is
`not_isTravellingFront_of_sq_lt`.

Source: Shyntar, Patel, Rhodes, Enderling and Hillen, Bull. Math. Biol. 84 (2022) 139 (PMC9613767),
Definition 2 and Theorem 1. -/
public theorem invasion_converges_to_minimal_front (F : VolumeLimitation)
    (hF : ContDiffOn ℝ 1 F (Icc 0 1)) {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    (∀ σ : ℝ, (∃ φ : ℝ → ℝ, IsTravellingFront F α d σ φ) ↔ invasionSpeed d α ≤ σ) ∧
      ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), IsInvasionData u₀ → IsReducedSolution F α d u₀ u →
        ∃ φ : ℝ → ℝ, IsTravellingFront F α d (invasionSpeed d α) φ ∧ ∃ m : ℝ → ℝ,
          Tendsto (fun τ ↦ m τ / τ) atTop (𝓝 (invasionSpeed d α)) ∧
          ∀ ε > 0, ∀ᶠ τ in atTop, ∀ x, |u (x + m τ) τ - φ x| < ε := by
  -- Only continuity of `F` from the given regularity is used for the slope limit.
  refine ⟨front_speeds F hα hd, ?_⟩
  intro u₀ u h₀ hu
  obtain ⟨P, rfl, _, hs, he⟩ := exists_law F hF.continuousOn hα hd
  obtain ⟨U, hU, m, _, hm, hlim⟩ := (Evolution.of_reduced he h₀ hu).converges
  rw [← hs]
  exact ⟨U.u, hU.travelling he, m, hm, hlim⟩

end WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted

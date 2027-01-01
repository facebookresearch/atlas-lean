/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ChemostatFeedbackStabilization
public import Mathlib.Analysis.Convex.Function

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.ChemostatFeedbackStabilizationWanted

/-- **Mortality dominance obstructs global chemostat stabilization.** Let `p₀ > 0`, `b ≥ 0`
and let `μ` be bounded and `C¹` on `[0, ∞)`, zero at zero and positive on `(0, ∞)`. For
`X' = (p₀ μ(S) - b - D) X` and `S' = D (Sin - S) - μ(S) X`, fix an equilibrium `(Xstar, Sstar)`
in `(0, ∞) × (0, Sin)` at dilution `Dstar > 0`. If some `Sbar ∈ (Sstar, Sin)`
satisfies `p₀ μ(Sin) < p₀ μ(Sbar) < b` and `μ' ≤ 0` on `[Sbar, Sin]`, every nonnegative
locally Lipschitz dilution on `stateSpace Sin` admits a trajectory leaving every compact
subset of that space and fails to stabilize the equilibrium. Escape is along the forward
lifetime, which may have a finite right endpoint since the law need only be locally Lipschitz
in the interior.

Here stabilization means the target is an equilibrium, every initial state has a unique
forward solution staying in the state space and converging to the target, and the target is
Lyapunov stable. For `p₀ = 1`, consider Haldane growth `M S / (K + S + a S²)` with positive
parameters, growth nondecreasing up to a peak and nonincreasing thereafter, or concave growth.
If `μ(Sin) > b`, `feedback` is positive and locally Lipschitz and stabilizes the equilibrium
for every `δ > 0` and `0 ≤ α < 1`; if `μ(Sin) < b`, no positive locally Lipschitz feedback
stabilizes it. There is no assertion at equality.

Source: [I. Karafyllis, E. Loko, M. Krstić and A. Chaillet, *Global Stabilization of Chemostats
with Nonzero Mortality and Substrate Dynamics* (arXiv:2502.09310, §2, Theorem 2 and the Haldane
discussion, and §5.2)][karafyllis2025global] (not read; unverified). -/
theorem_wanted mortality_dominance_obstructs_global_stabilization (μ : ℝ → ℝ)
    (p₀ b Sin Dstar Xstar Sstar : ℝ)
    (hp₀ : 0 < p₀) (hb : 0 ≤ b)
    (hμbounded : Bornology.IsBounded (μ '' Ici 0))
    (hμsmooth : ContDiffOn ℝ 1 μ (Ici 0))
    (hμzero : μ 0 = 0) (hμpos : ∀ S : ℝ, 0 < S → 0 < μ S)
    (hDstar : 0 < Dstar) (he : ![Xstar, Sstar] ∈ stateSpace Sin)
    (hbalance : p₀ * μ Sstar = b + Dstar)
    (hbiomass : Xstar = Dstar * (Sin - Sstar) / μ Sstar) :
    let Ω := stateSpace Sin
    let e : Fin 2 → ℝ := ![Xstar, Sstar]
    let F := fun (D : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) ↦
      Domains.Biology.Dynamics.Chemostat.vectorField (fun S ↦ p₀ * μ S) (D x) Sin p₀ x -
        ![b * x 0, 0]
    let stabilizes := fun D ↦
      F D e = 0 ∧
      (∀ x₀ ∈ Ω, ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ F D) (Ici 0) ∧
        MapsTo x (Ici 0) Ω ∧ Tendsto x atTop (𝓝 e) ∧
        ∀ T : ℝ, 0 ≤ T → ∀ y : ℝ → Fin 2 → ℝ, y 0 = x₀ →
          IsIntegralCurveOn y (fun _ ↦ F D) (Icc 0 T) → EqOn y x (Icc 0 T)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ → Fin 2 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F D) (Icc 0 t) → x 0 ∈ Ω → ‖x 0 - e‖ < η →
          ‖x t - e‖ < ε)
    ((∃ Sbar ∈ Ioo Sstar Sin, p₀ * μ Sin < p₀ * μ Sbar ∧ p₀ * μ Sbar < b ∧
        ∀ S ∈ Icc Sbar Sin, deriv μ S ≤ 0) →
      ∀ D : (Fin 2 → ℝ) → ℝ, (∀ x ∈ Ω, 0 ≤ D x) → LocallyLipschitzOn Ω D →
        ¬ stabilizes D ∧ ∃ (x : ℝ → Fin 2 → ℝ) (J : Set ℝ),
          (J = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ J = Ico 0 T) ∧
          IsIntegralCurveOn x (fun _ ↦ F D) J ∧ MapsTo x J Ω ∧
          ∀ K ⊆ Ω, IsCompact K → ∃ t ∈ J, ∀ u ∈ J, t ≤ u → x u ∉ K) ∧
    (p₀ = 1 →
      ((∃ M K a : ℝ, 0 < M ∧ 0 < K ∧ 0 < a ∧
          EqOn μ (fun S ↦ M * S / (K + S + a * S ^ 2)) (Ici 0)) ∨
        (∃ peak : ℝ, 0 ≤ peak ∧ MonotoneOn μ (Icc 0 peak) ∧ AntitoneOn μ (Ici peak)) ∨
        ConcaveOn ℝ (Ici 0) μ) →
      (b < μ Sin → ∀ δ α : ℝ, 0 < δ → 0 ≤ α → α < 1 →
        let D := feedback μ b Dstar Xstar Sstar δ α
        (∀ x ∈ Ω, 0 < D x) ∧ LocallyLipschitzOn Ω D ∧ stabilizes D) ∧
      (μ Sin < b → ∀ D : (Fin 2 → ℝ) → ℝ, (∀ x ∈ Ω, 0 < D x) → LocallyLipschitzOn Ω D →
        ¬ stabilizes D))

end WantedExt.Biology.ChemostatFeedbackStabilizationWanted

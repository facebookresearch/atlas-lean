/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Pharmacokinetics.FribergStabilityThreshold
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Nonlinear stability and periodic orbits of the Friberg model

These targets concern trajectories of the drug-free five-compartment field. Strict Hurwitz
stability and the transverse crossing at the critical feedback gain are spectral statements;
the crossing alone does not settle the existence, side, or stability of periodic orbits.
-/

@[expose] public section

namespace Friberg

open Filter Set MathlibExt.Analysis.ODE
open scoped Topology

/-- For positive common rate `k` and baseline `c`, when the feedback exponent is strictly between
zero and `40 √2 - 56`, the constant drug-free homeostatic state is Lyapunov stable and attracts
nearby states. Every sufficiently close initial state has a forward solution, and every forward
solution from that neighborhood tends to homeostasis as time tends to infinity. Forward solutions
satisfy the ODE for all nonnegative times. No claim is made here at the critical exponent.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Methods, Results and Fig. 2, classical
Friberg model, https://doi.org/10.1002/psp4.12514. -/
theorem_wanted subcritical_homeostasis_asymptotically_stable :
    ∀ k c γ : ℝ, 0 < k → 0 < c → 0 < γ → γ < criticalGain →
      let f := field k c γ 0
      let home : Fin 5 → ℝ := fun _ => c
      IsLyapunovStable f home ∧ ∃ δ > 0, ∀ x₀ ∈ Metric.ball home δ,
        (∃ u, IsForwardSolution f u ∧ u 0 = x₀) ∧
        ∀ u, IsForwardSolution f u → u 0 = x₀ → Tendsto u atTop (𝓝 home)

/-- For positive common rate `k` and baseline `c` and feedback `γ > 40 √2 - 56`, the drug-free
homeostatic state is unstable: some fixed neighborhood is exited by trajectories starting
arbitrarily close to homeostasis. The initial state and the trajectory through the exit time
have positive counts, and the ODE is required only up to that time. This does not assert that
every perturbation grows or that trajectories from arbitrary initial states approach a cycle.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results and Fig. 2, instability above
the classical Friberg threshold, https://doi.org/10.1002/psp4.12514. -/
theorem_wanted supercritical_homeostasis_unstable :
    ∀ k c γ : ℝ, 0 < k → 0 < c → criticalGain < γ →
      let home : Fin 5 → ℝ := fun _ => c
      ∃ ε > 0, ∀ δ > 0, ∃ T > 0, ∃ u : ℝ → Fin 5 → ℝ,
        dist (u 0) home < δ ∧ ε ≤ dist (u T) home ∧
        IsIntegralCurveOn u (fun _ => field k c γ 0) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ∀ i, 0 < u t i

/-- For positive common rate `k` and baseline `c`, the drug-free five-compartment system has
an orbitally asymptotically stable family of nonconstant periodic solutions on the side
`γ > 40 √2 - 56` sufficiently close to the threshold. Each orbit has positive counts and a
positive period. Solutions starting sufficiently close to the orbit exist for all forward times;
nearby trajectories stay close to its image and their distance to that image tends to zero.
As feedback decreases to the threshold, the periodic solutions approach the constant baseline
uniformly in time. This is a local bifurcation claim, not one about every supercritical gain.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results and Fig. 2, supercritical Hopf
bifurcation of the classical Friberg model, https://doi.org/10.1002/psp4.12514. -/
theorem_wanted supercritical_periodic_orbits :
    ∀ k c : ℝ, 0 < k → 0 < c → ∃ δ > 0, ∃ u : ℝ → ℝ → Fin 5 → ℝ,
      (∀ γ ∈ Ioo criticalGain (criticalGain + δ),
        let f := field k c γ 0
        let d := fun x => Metric.infDist x (range (u γ))
        IsIntegralCurve (u γ) (fun _ => f) ∧
        (∃ T > 0, Function.Periodic (u γ) T) ∧ (∃ t, u γ t ≠ u γ 0) ∧
        (∀ t i, 0 < u γ t i) ∧
        (∀ ε > 0, ∃ ρ > 0, ∀ v, IsForwardSolution f v → d (v 0) < ρ →
          ∀ t ≥ 0, d (v t) < ε) ∧
        (∃ ρ > 0, ∀ x₀, d x₀ < ρ → (∃ v, IsForwardSolution f v ∧ v 0 = x₀) ∧
          ∀ v, IsForwardSolution f v → v 0 = x₀ → Tendsto (fun t => d (v t)) atTop (𝓝 0))) ∧
      ∀ ε > 0, ∀ᶠ γ in 𝓝[>] criticalGain, ∀ t, dist (u γ t) (fun _ => c) < ε

end Friberg

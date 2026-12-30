/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LotkaVolterraWithFear
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Equilibria and spatial exclusion in competition with fear

The joint target includes the equilibrium classification, the contrast with the fear-free
system, and uniform convergence for spatially varying fear. The positive-fear example and
classification are `exists_bistable_with_fear` and `equilibria_and_bistability`.
-/

public section

open Set Filter MeasureTheory
open MathlibExt.Analysis.PDE.CylinderSobolev (HasZeroNormalDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.Dynamics.LotkaVolterraWithFear

/-- **Equilibria and spatial exclusion in competition with fear.** For all positive rates and
nonnegative constant fear, the axial and positive equilibria and their two-root stability
satisfy `EquilibriumLaw`. For some positive rates and positive fear a positive equilibrium
and a boundary equilibrium are simultaneously Lyapunov stable and locally attracting relative
to forward solutions, but for zero fear this never happens. In the two-root case the additional
conditions are `b₁b₂ > 2c₁c₂`, `k < (b₁²a₂ − a₁c₂b₁)/(a₁²c₂)`, positive discriminant and both
quadratic-formula values in `(0,a₁/c₁)`. The smaller value of `v` and the `v`-only equilibrium
give local exponential stability relative to forward solutions.

For the spatial assertion let `Ω` be a bounded open connected nonempty subset of real
`n`-space, `d₁,d₂ > 0`, and `k` a nonnegative continuously differentiable function on `Ω` with
null zero set there. Assume `a₁/a₂ > max(b₁/c₂, c₁/b₂)`. Consider any nonnegative solution
continuous on `[0,∞) × closure Ω` with constant positive initial values. At positive times it
is twice continuously differentiable in space in `Ω` and satisfies the homogeneous Neumann
condition in the weak sense (`HasZeroNormalDerivOn`) on each spatial slice. In the interior,
`uₜ = d₁ Δu + u(a₁ − b₁u − c₁v)` and `vₜ = d₂ Δv + v(a₂/(1 + k(x)u) − b₂v − c₂u)`.
Then `u` tends uniformly to `a₁/b₁` and `v` tends uniformly to zero on `Ω` as time tends to
infinity. This is a convergence assertion, not an existence assertion. The admissible-root
conditions, forward-solution stability convention and weak boundary formulation are specified
here.

Source: [V. Srivastava, E. M. Takyi and R. D. Parshad, *The effect of “fear” on two species
competition* (Theorems 2.1, 2.18 and 3.9)][srivastava2022fear] (not read; unverified). -/
theorem_wanted equilibria_and_exclusion :
    (∀ p : Rates, ∀ k ≥ 0, EquilibriumLaw p k) ∧
    (∃ p : Rates, ∃ k > 0, MixedBistability p k) ∧
    (∀ p : Rates, ¬ MixedBistability p 0) ∧
    ∀ (p : Rates) (n : ℕ) (Ω : Set (E n)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∀ d₁ d₂ : ℝ, 0 < d₁ → 0 < d₂ →
      ∀ k : E n → ℝ, ContDiffOn ℝ 1 k Ω → (∀ x ∈ Ω, 0 ≤ k x) →
      volume {x ∈ Ω | k x = 0} = 0 → max (p.b₁ / p.c₂) (p.c₁ / p.b₂) < p.a₁ / p.a₂ →
      ∀ u₀ v₀ : ℝ, 0 < u₀ → 0 < v₀ → ∀ u v : ℝ → E n → ℝ,
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ closure Ω) →
      ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ closure Ω) →
      (∀ x ∈ Ω, u 0 x = u₀ ∧ v 0 x = v₀) →
      (∀ t > 0, ContDiffOn ℝ 2 (u t) Ω ∧ ContDiffOn ℝ 2 (v t) Ω ∧
        HasZeroNormalDerivOn Ω (u t) ∧ HasZeroNormalDerivOn Ω (v t) ∧
        ∀ x ∈ Ω, 0 ≤ u t x ∧ 0 ≤ v t x ∧
        HasDerivAt (fun s => u s x)
          (d₁ * Laplacian.laplacian (u t) x + (field p (k x) (u t x, v t x)).1) t ∧
        HasDerivAt (fun s => v s x)
          (d₂ * Laplacian.laplacian (v t) x + (field p (k x) (u t x, v t x)).2) t) →
      TendstoUniformlyOn u (fun _ => p.a₁ / p.b₁) atTop Ω ∧
      TendstoUniformlyOn v (fun _ => 0) atTop Ω

end Domains.Biology.Dynamics.LotkaVolterraWithFear

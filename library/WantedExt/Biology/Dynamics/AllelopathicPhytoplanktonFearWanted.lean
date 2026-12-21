/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
public import MathlibExt.Analysis.PDE.NeumannCylinder

/-!
# Global classical solutions of the diffusive allelopathic phytoplankton model with fear

The diffusive version of the allelopathic phytoplankton model with fear of
`Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear`, on a smooth bounded domain `Ω ⊆ ℝⁿ`
with homogeneous Neumann conditions,

  `u_t = d₁ Δu + b u (1 - u - c v)`,  `v_t = d₂ Δv + v (1 / (1 + k u) - v - a u - m u v)`,

has global classical solutions from nonnegative bounded initial data, and they are unique. Chen,
Chen, Srivastava and Parshad obtain this for their system (32) in their Section 8, as Lemmas 5 and
6, by applying the classical results they recall for the general reaction–diffusion system (30):
Lemmas 3 and 4 and Theorem 11, which also give the uniqueness. With uniqueness, the spatially
homogeneous solutions that `dynamics_stability_saddleNode` (item 6) builds from the forward
solutions of the kinetic system with positive parameters, `x(0) > 0` and `y(0) ≥ 0` would be the
solutions from constant initial data (not proved here). The proof needs parabolic regularity and
comparison theory for Neumann problems, which Mathlib and ATLAS lack.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of an
allelopathic phytoplankton model with fear effect*, arXiv:2309.08383 (2023), version 1, Section 8.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.AllelopathicPhytoplanktonFearWanted

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- **Diffusive allelopathic phytoplankton model with fear: global classical solutions.** Let
`Ω ⊆ ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`) be a smooth bounded domain (`IsSmoothBoundedDomain`)
with `Ω = {x | ρ x < 0}` for a `C^∞` function `ρ : ℝⁿ → ℝ` whose derivative does not vanish where
`ρ = 0`, let `d₁, d₂, a, b, c, k, m > 0`, and let `u₀, v₀ : ℝⁿ → ℝ` be measurable with
`0 ≤ u₀(x), v₀(x) ≤ M` for every `x ∈ Ω`. Then there is a classical solution `(u, v)` for `t > 0`
of the diffusive model with zero derivative in the direction `∇ρ` on `∂Ω`
(`IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v`) such that for every `T` some `B` has
`0 ≤ u(t, x), v(t, x) ≤ B` for all `t ∈ (0, T]` and `x ∈ Ω`, and
`∫_Ω |u(t, x) - u₀(x)| dx → 0` and `∫_Ω |v(t, x) - v₀(x)| dx → 0` as `t → 0⁺`. Every classical
solution `(u', v')` with the same three properties equals `(u, v)` at every `t > 0` and `x ∈ Ω`.

The source's Lemmas 3 and 4 and Theorem 11 are stated for the general reaction–diffusion system
(30), with `dᵢ > 0`: a unique classical solution up to a maximal time, at which the `L^∞` norm
blows up if that time is finite, and global strong solutions. Its Section 8 applies them to its
system (32), whose fear function `k(x)` may vary in space, as Lemma 5 (nonnegativity) and Lemma 6
(classical solutions, `(u, v) ∈ C¹(0, T; C²(Ω))` for every `T`, for `(u₀, v₀) ∈ L^∞(Ω)`). The
reading of the initial condition in `L¹`, and the class in which uniqueness is stated (classical
solutions that are nonnegative and bounded on each `(0, T]`), are choices made here.

Source: S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1,
Section 8: Lemmas 3 and 4 and Theorem 11, for system (30), applied to system (32) as Lemmas 5
and 6. -/
public theorem_wanted diffusive_global_classical {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hΩρ : Ω = {x | ρ x < 0}) (hρ0 : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    {d₁ d₂ a b c k m : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk : 0 < k) (hm : 0 < m) {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : Measurable u₀)
    (hv₀ : Measurable v₀) {M : ℝ}
    (h₀ : ∀ x ∈ Ω, 0 ≤ u₀ x ∧ u₀ x ≤ M ∧ 0 ≤ v₀ x ∧ v₀ x ≤ M) :
    ∃ u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v ∧
        (∀ T, ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, 0 ≤ u t x ∧ u t x ≤ B ∧ 0 ≤ v t x ∧ v t x ≤ B) ∧
        Tendsto (fun t => ∫ x in Ω, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun t => ∫ x in Ω, |v t x - v₀ x|) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ u' v' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        IsClassicalSolution Ω ρ d₁ d₂ a b c k m u' v' →
        (∀ T, ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
          0 ≤ u' t x ∧ u' t x ≤ B ∧ 0 ≤ v' t x ∧ v' t x ≤ B) →
        Tendsto (fun t => ∫ x in Ω, |u' t x - u₀ x|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun t => ∫ x in Ω, |v' t x - v₀ x|) (𝓝[>] 0) (𝓝 0) →
        ∀ t, 0 < t → ∀ x ∈ Ω, u' t x = u t x ∧ v' t x = v t x

end WantedExt.Biology.Dynamics.AllelopathicPhytoplanktonFearWanted

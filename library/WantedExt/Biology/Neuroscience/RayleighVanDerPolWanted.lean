/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.RayleighVanDerPol
public import Mathlib.Order.LiminfLimsup

/-!
# Bounded synchronization of Rayleigh–van der Pol trajectories

The Lyapunov targets specify the optimal QUAD-affine coupling threshold and an asymptotic
error bound for each forward solution with bounded positions and velocities. The contraction
target concerns complete graphs and solutions whose associated virtual trajectories stay
in a prescribed box. The eventual tolerance and transient in both targets are specific to
the network trajectory.

The statements follow the ATLAS roadmap entry *Bounded synchronization of heterogeneous
Rayleigh–van der Pol oscillators*. Its reference is F. Alderisio, B. G. Bardy and M. di
Bernardo, *Entrainment and synchronization in networks of Rayleigh–van der Pol oscillators
with diffusive and Haken–Kelso–Bunz couplings*, Biological Cybernetics 110 (2016), 151–169,
Definitions 1–6, Theorems 1–2 and Corollary 1, Eqs. 8, 25, 36–46 (not read; unverified).
-/

namespace WantedExt.Biology.Neuroscience.RayleighVanDerPolWanted

open Domains.Biology.Neuroscience.RayleighVanDerPol
open Filter Set

/-- For positive common gain `γ` and algebraic connectivity `μ`, minimizing the ratio of
`max(w, γ p₂)` to `μ min(p₁, p₂)` over all positive triples gives `γ / μ`. This is an
attained minimum, not just an infimum.

Source: ATLAS, *Bounded synchronization of heterogeneous Rayleigh–van der Pol oscillators*,
Lyapunov theorem, coupling threshold. -/
public theorem_wanted quad_affine_threshold (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) :
    IsLeast (range fun q : QuadWeights => max q.w (γ * q.p₂) / (μ * min q.p₁ q.p₂))
      (γ / μ)

/-- **Trajectory-dependent Lyapunov estimate.** Let a finite connected simple graph with
at least two vertices have row-normalized Laplacian with least positive eigenvalue `μ`.
All oscillators have the same positive velocity gain `γ`, and the diffusion strength in both
coordinates is `c > γ / μ`. Every solution on the nonnegative time axis with finite suprema
`p` and `v` of absolute position and velocity over all nodes and times on that axis achieves
bounded synchronization.

With `a`, `b`, `w` the largest absolute values of `α`, `β`, `ω` respectively, the Euclidean
norm of each unforced field minus `(0, γ x₂)` is at most `M = (1 + a p² + b v²) v + w² p`
along the solution. For positive weights `p₁`, `p₂`, `W₁₁`, put
`d = c μ min(p₁, p₂) - max(W₁₁, γ p₂)`. Whenever `d > 0`, the upper limit of the Euclidean
error about the arithmetic mean is at most `√N M max(p₁, p₂) / d`, where `N` counts the
nodes. These bounds have an attained minimum. Every tolerance strictly above it is positive
and bounds the error after some transient. For fixed trajectory data and weights, the bound
is nonincreasing in the strength on the positive-margin region.

Source: ATLAS, *Bounded synchronization of heterogeneous Rayleigh–van der Pol oscillators*,
Lyapunov theorem and its QUAD-affine expansion. -/
public theorem_wanted quad_affine_synchronization {ι : Type*} [Fintype ι] [Nontrivial ι]
    [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (hG : G.Connected)
    (θ : ι → Parameters) (γ μ c : ℝ) (hγ : 0 < γ) (hcommon : ∀ i, (θ i).γ = γ)
    (hμ : IsAlgebraicConnectivity G μ) (hc : γ / μ < c)
    (x : ℝ → ι → ℝ × ℝ) (hx : IsIntegralCurveOn x (fun _ => fullStateField G θ c) (Ici 0))
    (p v : ℝ) (hp : IsComponentSupremum x Prod.fst p) (hv : IsComponentSupremum x Prod.snd v) :
    let M := heterogeneityBound θ p v
    let N := Fintype.card ι
    (∀ t ≥ (0 : ℝ), ∀ i,
      let g := hkbField (θ i) (x t i) 0 - (0, γ * (x t i).2)
      Real.sqrt (g.1 ^ 2 + g.2 ^ 2) ≤ M) ∧
    BoundedSynchronization x ∧
    (∀ q : QuadWeights, 0 < q.margin γ μ c →
      limsup (fun t => synchronizationError (x t)) atTop ≤ q.errorBound N M γ μ c) ∧
    (∀ q : QuadWeights, AntitoneOn (q.errorBound N M γ μ) {s | 0 < q.margin γ μ s}) ∧
    ∃ ε₀ : ℝ, IsLeast ((fun q : QuadWeights => q.errorBound N M γ μ c) ''
        {q | 0 < q.margin γ μ c}) ε₀ ∧
      ∀ ε > ε₀, IsSynchronizedWithin x ε

-- The box concerns the particular virtual trajectories starting at the nodes of x,
-- not virtual solutions from arbitrary initial states outside the box.
/-- **Complete-graph contraction criterion.** Consider any forward trajectory `x` of `N ≥ 2`
oscillators with full-state diffusion of strength `c > 0` on the unweighted complete graph.
Let `a`, `b`, `g`, `w` be the respective arithmetic means of `α`, `β`, `γ`, `ω`, with
`a > 0` and `b > 0`. Suppose the virtual oscillator driven by `x` from each node's initial
state, with mean parameters and that node's acceleration mismatch, has absolute position
at most `P` and absolute velocity at most `V` throughout nonnegative time. If
`(N - 1) / N · (2 a P V + w² + g) < c < (N - 1) / N`, then the synchronization error of
`x` stays at or below some positive tolerance after a finite transient.

Source: ATLAS, *Bounded synchronization of heterogeneous Rayleigh–van der Pol oscillators*,
contraction theorem and its expansion. -/
public theorem_wanted complete_graph_contraction {ι : Type*} [Fintype ι] [Nontrivial ι]
    [DecidableEq ι] (θ : ι → Parameters) (c P V : ℝ) (hc : 0 < c)
    (hα : 0 < (meanParameters θ).α) (hβ : 0 < (meanParameters θ).β)
    (hwindow : let N := (Fintype.card ι : ℝ)
               let avg := meanParameters θ
               (N - 1) / N * (2 * avg.α * P * V + avg.ω ^ 2 + avg.γ) < c ∧ c < (N - 1) / N)
    (x : ℝ → ι → ℝ × ℝ) (hx : IsIntegralCurveOn x (fun _ => fullStateField ⊤ θ c) (Ici 0))
    (z : ι → ℝ → ℝ × ℝ) (hinit : ∀ i, z i 0 = x 0 i)
    (hz : ∀ i, IsIntegralCurveOn (z i) (virtualField θ c x i) (Ici 0))
    (hbox : ∀ i, ∀ t ≥ (0 : ℝ), |(z i t).1| ≤ P ∧ |(z i t).2| ≤ V) :
    BoundedSynchronization x

end WantedExt.Biology.Neuroscience.RayleighVanDerPolWanted

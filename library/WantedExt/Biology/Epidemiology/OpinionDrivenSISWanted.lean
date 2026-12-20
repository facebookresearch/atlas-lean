/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.OpinionDrivenSIS

/-!
# Wanted: second transcritical bifurcation and bistable convergence in the NOD-SIS model

The opinion-driven SIS model, its equilibria, the threshold behaviour at `β̄ = δ`, the SIS
equivalence for weak urgency, the opinionated roots of `f₂` and the count of four equilibria
above the second threshold `β̄* = δ k_p / (k_p - 1 + u_0)` are in
`Domains.Biology.Epidemiology.OpinionDrivenSIS`. Two results that need deeper tools are
stated in this file:

* `transcritical_at_betaStar`: if `δ > 0`, `τ_x > 0`, `0 ≤ k_x < 1 / 3`, `0 ≤ u_0 < 1`,
  `k_p + u_0 > 1`, `β̄* < 1` and, for the parameter set's own `β̄`, the roots of `f₂` in
  `(-1, 1) \ {0}` are exactly `x*₋ ≤ x*₊`, then near `(1 - δ / β̄*, 0)` and `β̄ = β̄*` the
  equilibria are the IEE and one opinionated branch `x = x_b(β̄)`, with `x_b > 0` for `β̄ < β̄*`
  (unstable) and `x_b < 0` for `β̄ > β̄*` (locally asymptotically stable); this needs the implicit
  function theorem and a local saddle analysis.
* `tendsto_oee_of_pos`: if `δ > 0`, `τ_x > 0`, `k_p > 0`, `0 ≤ k_x < 1 / 3`, `0 ≤ u_0 < 1`,
  `k_p + u_0 > 1`, `β̄* < β̄`, `β̄* < 1` and the roots of `f₂` in `(-1, 1) \ {0}` are exactly
  `x*₋ ≤ x*₊`, then every forward solution starting in `(0, 1) × (0, 1)` converges to `OEE⁺`;
  this needs convergence of bounded trajectories of planar cooperative systems.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted

open Set Filter Topology
open Domains.Biology.Epidemiology.OpinionDrivenSIS
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

/-- **Second transcritical bifurcation at `β̄ = β̄*`.** Let `δ > 0`, `τ_x > 0`, `0 ≤ k_x < 1 / 3`,
`0 ≤ u_0 < 1`, `k_p + u_0 > 1` and `β̄* = δ k_p / (k_p - 1 + u_0) < 1`, and suppose that, at the
transmissibility `β̄` of `P`, the roots of `f₂` in `(-1, 1) \ {0}` are exactly `x*₋ ≤ x*₊`. There
are `ε, r > 0` and a function `x_b`, continuous on `(β̄* - ε, β̄* + ε)` with `x_b(β̄*) = 0`,
`x_b(β̄) > 0` for `β̄* - ε < β̄ < β̄*` and `x_b(β̄) < 0` for `β̄* < β̄ < β̄* + ε`, such that for
every `β̄ ∈ (β̄* - ε, β̄* + ε)`:

* the equilibria `z` with `‖z - (1 - δ / β̄*, 0)‖ < r` are exactly the IEE `(1 - δ / β̄, 0)` and
  the opinionated state `(1 - δ / (β̄ (1 + x_b(β̄))), x_b(β̄))`;
* for `β̄ < β̄*` the opinionated state is not Lyapunov stable;
* for `β̄ > β̄*` the opinionated state (the risk-averse `OEE⁻`) is locally asymptotically stable:
  it is Lyapunov stable, and every forward solution starting close enough to it converges to it.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.3. -/
theorem_wanted transcritical_at_betaStar (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkx0 : 0 ≤ P.kx) (hkx : P.kx < 1 / 3) (hu0 : 0 ≤ P.u0) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs1 : P.betaStar < 1)
    (hroots : ∃ xm xp : ℝ, xm ≤ xp ∧ P.opinionatedRoots = {xm, xp}) :
    ∃ ε > 0, ∃ r > 0, ∃ xb : ℝ → ℝ,
      ContinuousOn xb (Ioo (P.betaStar - ε) (P.betaStar + ε)) ∧ xb P.betaStar = 0 ∧
      (∀ b ∈ Ioo (P.betaStar - ε) P.betaStar, 0 < xb b) ∧
      (∀ b ∈ Ioo P.betaStar (P.betaStar + ε), xb b < 0) ∧
      ∀ b ∈ Ioo (P.betaStar - ε) (P.betaStar + ε),
        (∀ z : Fin 2 → ℝ, ‖z - (P.withBeta P.betaStar).iee‖ < r →
          ((P.withBeta b).field z = 0 ↔
            z = (P.withBeta b).iee ∨ z = (P.withBeta b).oee (xb b))) ∧
        (b < P.betaStar → ¬ IsLyapunovStable (P.withBeta b).field ((P.withBeta b).oee (xb b))) ∧
        (P.betaStar < b →
          IsLyapunovStable (P.withBeta b).field ((P.withBeta b).oee (xb b)) ∧
          ∃ ρ > 0, ∀ z : ℝ → Fin 2 → ℝ, IsForwardSolution (P.withBeta b).field z →
            ‖z 0 - (P.withBeta b).oee (xb b)‖ < ρ →
              Tendsto z atTop (𝓝 ((P.withBeta b).oee (xb b))))

/-- **Bistability: risk seekers converge to `OEE⁺`.** Let `δ > 0`, `τ_x > 0`, `k_p > 0`,
`0 ≤ k_x < 1 / 3`, `0 ≤ u_0 < 1`, `k_p + u_0 > 1`, `β̄ > β̄*` and `β̄* < 1`, and suppose the roots
of `f₂` in `(-1, 1) \ {0}` are exactly `x*₋ ≤ x*₊`. Then every forward solution `z` of the
NOD-SIS model with `p(0) ∈ (0, 1)` and `x(0) ∈ (0, 1)` converges to the risk-seeking equilibrium
`OEE⁺ = (1 - δ / (β̄ (1 + x*₊)), x*₊)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Corollary IV.1 ii). -/
theorem_wanted tendsto_oee_of_pos (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkp : 0 < P.kp) (hkx0 : 0 ≤ P.kx) (hkx : P.kx < 1 / 3) (hu0 : 0 ≤ P.u0)
    (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    (hβs1 : P.betaStar < 1) {xm xp : ℝ}
    (hle : xm ≤ xp) (hroots : P.opinionatedRoots = {xm, xp}) {z : ℝ → Fin 2 → ℝ}
    (hz : IsForwardSolution P.field z) (hp0 : z 0 0 ∈ Ioo 0 1) (hx0 : z 0 1 ∈ Ioo 0 1) :
    Tendsto z atTop (𝓝 (P.oee xp))

end WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted

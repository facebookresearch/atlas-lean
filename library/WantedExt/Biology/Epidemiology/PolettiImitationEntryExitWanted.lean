/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PolettiImitationEntryExit
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convergence to the singular orbit in the Poletti imitation-dynamics model

The model, its slow and fast limit systems, the entry–exit integrals, Proposition 1 and the
encoding of singular orbits are in `Domains.Biology.Epidemiology.PolettiImitationEntryExit`. The
statement below is Theorem 1 of S. Schecter, *Geometric singular perturbation theory analysis of
an epidemic model with spontaneous human behavioral change*, J. Math. Biol. 82 (2021), article 54:
for a singular orbit that terminates after finitely many steps and never exits a sheet at the
threshold `I = I_c`, the orbits of the fast system (13)–(15) from the same initial point converge to
it as `ε → 0`, and so do their limit points `(S_f^ε, 0, 1)`. Orbit convergence is stated in the
Hausdorff extended distance; a set and its closure are at distance `0`, so neither side needs its
limit points. The statement also asks for solutions of the fast system for every `ε > 0`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PolettiImitationEntryExitWanted

open Domains.Biology.Epidemiology.PolettiImitationEntryExit
open Set Filter
open scoped Topology

/-- **Theorem 1: orbits converge to the singular orbit** (Schecter 2021). Let the parameters be
admissible and let `(S₀, I₀, x₀)` have `S₀ > 0`, `I₀ > 0`, `S₀ + I₀ ≤ 1`, `I₀ ≠ I_c` and
`0 < x₀ < 1`. Let `(S j, I j)`, `j ≤ n`, with exit times `τ j` form a singular orbit from
`(S₀, I₀)` (`IsSingularOrbit`) that never exits a sheet at the threshold (`I j (τ j) ≠ I_c` for
`j < n`), and let `S n (t) → S_f`. Then:

1. for every `ε > 0` the fast system (13)–(15) has a solution from `(S₀, I₀, x₀)` on `τ ≥ 0`;
2. for any choice of such solutions `(Sε ε, Iε ε, xε ε)`, the Hausdorff extended distance
   between the orbit `{(Sε ε τ, Iε ε τ, xε ε τ) : τ ≥ 0}` and the singular orbit
   `singularOrbitSet P S₀ I₀ x₀ n S I τ` tends to `0` as `ε → 0⁺`;
3. for all small `ε > 0` the solution converges, as `τ → ∞`, to an equilibrium `(S_f^ε, 0, 1)`,
   and `S_f^ε → S_f` as `ε → 0⁺`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Theorem 1 (Sect. 4.6), proof in
Sect. 6.5. -/
theorem_wanted tendsto_singularOrbitSet {P : Params} (hP : P.Admissible) {S₀ I₀ x₀ : ℝ}
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hSI : S₀ + I₀ ≤ 1) (hIc : I₀ ≠ threshold P) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) {n : ℕ} {S I : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    (hsing : IsSingularOrbit P S₀ I₀ n S I τ) (hdeg : ∀ j < n, I j (τ j) ≠ threshold P)
    {Sf : ℝ} (hSf : Tendsto (S n) atTop (𝓝 Sf)) :
    (∀ ε, 0 < ε → ∃ S' I' x' : ℝ → ℝ, IsFastSolution P ε S' I' x' ∧
      S' 0 = S₀ ∧ I' 0 = I₀ ∧ x' 0 = x₀) ∧
    ∀ Sε Iε xε : ℝ → ℝ → ℝ, (∀ ε, 0 < ε → IsFastSolution P ε (Sε ε) (Iε ε) (xε ε) ∧
        Sε ε 0 = S₀ ∧ Iε ε 0 = I₀ ∧ xε ε 0 = x₀) →
      Tendsto (fun ε => Metric.hausdorffEDist ((fun t => (Sε ε t, Iε ε t, xε ε t)) '' Ici 0)
        (singularOrbitSet P S₀ I₀ x₀ n S I τ)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ Sfε : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0,
          Tendsto (fun t => (Sε ε t, Iε ε t, xε ε t)) atTop (𝓝 (Sfε ε, 0, 1))) ∧
        Tendsto Sfε (𝓝[>] 0) (𝓝 Sf)

end WantedExt.Biology.Epidemiology.PolettiImitationEntryExitWanted

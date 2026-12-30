/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.TypeGraphHittingTime

/-!
# Growth of non-target types on a type graph

Start with `z` root cells on a finite acyclic type graph with distinct root and target, positive
root fitness `λ`, strictly smaller fitness `λ(x) < λ` at every intermediate type, and no outgoing
edge from the target. Nicholson and Antal's Theorem 3 states that almost surely every non-target
population grows like `W Φ_x e^{λ t}`, with `W` of binomial–Erlang law.

The centred hitting-time limit is proved in
`Domains.Biology.CancerGenomics.TypeGraphHittingTimeLimit`.

The path weights, the last-edge recursion `φ_y = ∑_{x → y} Φ_x ν(x, y)`, the path-graph formulas
of equation (9), the identity between equations (4) and (5), the limits of the limit law and the
divergence of the centring `μ` as the seeding rates vanish are proved in
`Domains.Biology.CancerGenomics.TypeGraphHittingTime`.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology Real
open Domains.Biology.CancerGenomics.TypeGraphHittingTime

open scoped NNReal ENNReal

/-- **Almost sure exponential growth of the non-target types.** Let `M` be a model whose type
graph is acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, in
which every type other than the root and the target is less fit than the root, `λ(x) < λ`, and
whose target has no outgoing edge. Start from `z` root cells. Then there is a random variable
`W` of the driving steps, whose law is the binomial–Erlang mixture with `z` trials, success
probability `λ/α` and rate `λ/α` (the law of a sum of `K` independent exponential variables of
rate `λ/α` with `K` binomial with `z` trials and success probability `λ/α`), such that for
almost every driving sequence `ω` of law `M.inputMeasure` and every type `x` other than the
target,

$$\lim_{t \to \infty} e^{-\lambda t} Z_x(t) = W(\omega)\, \Phi_x,$$

where `Φ_1 = 1` and `Φ_x = φ_x / (λ - λ(x))` for the other types.

Source: M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3. -/
public theorem_wanted ae_tendsto_population {V : Type*} [Fintype V] [DecidableEq V]
    (M : Model V) (hM : M.Assumptions) (hsink : ∀ y, ¬ M.graph.Adj M.target y) (z : ℕ) :
    ∃ W : (ℕ → ((V → ℕ) → V → ℕ) × ℝ) → ℝ,
      HasLaw W (binomialErlangMeasure z (M.rootFitness / M.birth M.root)
        (M.rootFitness / M.birth M.root)) M.inputMeasure ∧
      ∀ᵐ ω ∂M.inputMeasure, ∀ x, x ≠ M.target →
        Tendsto (fun t : ℝ => Real.exp (-(M.rootFitness * t)) * (M.population z ω t x : ℝ))
          atTop (𝓝 (W ω * M.growthAmplitude x))

end WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted

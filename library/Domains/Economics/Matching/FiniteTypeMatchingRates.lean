/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# Meeting rates and the population equation for finitely many types

The meeting rate for an ordered pair of types depends continuously on the population
distribution. Multiplying by the share of the first type gives a flow. This flow is symmetric
in the pair and Lipschitz on the simplex in the Euclidean norm.

A type can change spontaneously or after a meeting. These two contributions determine
the off-diagonal transition rates. Each row sums to zero. A population path starts at the
given distribution and evolves by multiplying its row vector by the current rate matrix.
The time derivative at zero is taken from the right.

## References

* [D. Duffie, L. Qiao and Y. Sun, *Continuous time random matching* (2025, §2,
  pp. 1757–1759, parameters (i)–(iv), footnote 10 and equations (1)–(2))][duffie2025matching].
-/

namespace Domains.Economics.Matching

open Convexity ProbabilityTheory

/-- **Meeting rates and the population equation for finitely many types.** For `K ≥ 2`,
the types are indexed by `Fin K`. A population distribution is a nonnegative row of weights
summing to one. The initial distribution is `p₀`. For distinct `k, r`, the nonnegative rate
`η k r` describes a change from `k` to `r` without meeting anyone. Diagonal entries of `η`
are ignored.

For each ordered pair `k, l`, the rate `θ k l p` at which a type-`k` agent meets type `l`
is nonnegative and continuous in the distribution `p`. The flow `pₖ θₖₗ(p)` equals
`pₗ θₗₖ(p)` and is Lipschitz in the Euclidean norm on the simplex. The distribution `ν k l`
gives the new type of the first participant. For `r ≠ k`, the rate `R(p)ₖᵣ` equals
`ηₖᵣ + ∑ₗ θₖₗ(p) νₖₗ,ᵣ`, including meetings with agents of the same type. The rate matrix
has zero row sums, so `R(p)ₖₖ` is minus the sum of the other entries of row `k`.

The path `x` starts at `p₀` and satisfies `x′(t) = x(t) R(x(t))` for `t ≥ 0`. The derivative
at zero is from the right. The values chosen for negative times have no effect.

Source: [D. Duffie, L. Qiao and Y. Sun, *Continuous time random matching* (2025, §2,
pp. 1757–1759, parameters (i)–(iv), footnote 10 and equations (1)–(2))][duffie2025matching].
The endpoint convention makes the nonnegative time domain explicit. -/
@[expose] public def IsFiniteTypeMatchingPath {K : ℕ} (p₀ : StdSimplex ℝ (Fin K))
    (η : Fin K → Fin K → ℝ) (θ : Fin K → Fin K → StdSimplex ℝ (Fin K) → ℝ)
    (ν : Fin K → Fin K → StdSimplex ℝ (Fin K))
    (R : StdSimplex ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (x : ℝ → StdSimplex ℝ (Fin K)) : Prop :=
  let row (p : StdSimplex ℝ (Fin K)) : Fin K → ℝ := fun i => p.weights i
  let point (p : StdSimplex ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (row p)
  2 ≤ K ∧
  (∀ k r, k ≠ r → 0 ≤ η k r) ∧
  (∀ k l, Continuous (θ k l) ∧
    (∀ p, 0 ≤ θ k l p) ∧
    (∀ p, row p k * θ k l p = row p l * θ l k p) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ p q,
      |row p k * θ k l p - row q k * θ k l q| ≤ C * dist (point p) (point q)) ∧
  (∀ p, IsRateMatrix (R p) ∧
    ∀ k r, k ≠ r → R p k r = η k r + ∑ l, θ k l p * (ν k l).weights r) ∧
  x 0 = p₀ ∧
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun u => row (x u)) (Matrix.vecMul (row (x t)) (R (x t))) (Set.Ici 0) t

end Domains.Economics.Matching

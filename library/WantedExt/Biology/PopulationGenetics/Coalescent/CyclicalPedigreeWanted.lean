/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.BranchingProcess.GaltonWatson

/-! # The giant component of a cyclical pedigree -/

@[expose] public section

open Filter Topology ProbabilityTheory Quiver
open MathlibExt.Probability.GaltonWatson (extinctionProb)

namespace Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree

/-- In Wakeley's cyclical pedigree on $N = n + 1$ individuals, sample two independent uniform
parents for each individual, independently across individuals, once for all generations. Let
$x$ be the survival probability from one ancestor with Poisson$(2)$ offspring. It is the
unique positive solution of $1-x=\exp(-2x)$.

For some deterministic $r_N \to 0$ and every $\varepsilon>0$, the following hold together
with probability tending to one as $N\to\infty$:

* There is a unique largest strongly connected component $S$ and $||S|/N-x|<\varepsilon$.
  Neither parent of any member of $S$ lies outside $S$.
* Every vertex outside $S$ has a directed path without repeated vertices into $S$ of length
  at most $(1+r_N)\log\log N/\log 2$. From each such vertex at most
  $2(1+r_N)\log N/(-\log(4x(1-x)))$ vertices are reachable without meeting $S$, counting
  the starting vertex. The same bound applies to every component other than $S$.
* Choosing a parent slot with probability $1/2$ each gives a walk with a unique stationary
  distribution among all probability distributions, assigning no mass outside $S$.

Source: [J. Blath, S. Kadow and M. Ortgiese, *The largest strongly connected component in
Wakeley et al's cyclical pedigree model* (arXiv:1405.7276, §2, Theorem 3.1, Corollary 3.3,
Propositions 4.6 and 4.7)][blath2014cyclical] (not read; unverified). -/
theorem_wanted giant_stronglyConnectedComponent :
    let x := 1 - extinctionProb (poissonMeasure 2)
    0 < x ∧ 1 - x = Real.exp (-2 * x) ∧
    (∀ y : ℝ, 0 < y → 1 - y = Real.exp (-2 * y) → y = x) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        let N := n + 1
        let depth := Real.log (Real.log N) / Real.log 2 * (1 + r N)
        let bound := 2 / (-Real.log (4 * x * (1 - x))) * Real.log N * (1 + r N)
        (law N).real {p |
          letI := quiver p
          let vertices (D : StronglyConnectedComponent (Fin N)) :=
            {v : Fin N | StronglyConnectedComponent.mk v = D}
          ∃ C : StronglyConnectedComponent (Fin N),
            let S := vertices C
            |(S.ncard : ℝ) / N - x| < ε ∧
            (∀ D, D ≠ C → (vertices D).ncard < S.ncard ∧ ((vertices D).ncard : ℝ) ≤ bound) ∧
            (∀ v ∈ S, ∀ i, p v i ∈ S) ∧
            (∀ v : Fin N, v ∉ S →
              (∃ w ∈ S, ∃ q : Quiver.Path v w, q.vertices.Nodup ∧ (q.length : ℝ) ≤ depth) ∧
              ({w : Fin N | ∃ q : Quiver.Path v w, ∀ u ∈ q.vertices, u ∉ S}.ncard : ℝ) ≤
                bound) ∧
            ∃ π : StochasticMatrix.Distribution n, (walk p).IsStationary π ∧
              (∀ ρ, (walk p).IsStationary ρ → ρ = π) ∧ Function.support π.val ⊆ S})
        atTop (𝓝 1)

end Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree

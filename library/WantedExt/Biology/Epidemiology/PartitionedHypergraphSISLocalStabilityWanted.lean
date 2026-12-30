/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PartitionedHypergraphSIS
public import MathlibExt.Analysis.ODE.StabilityInSet
public import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local stability of the disease-free state of the partitioned hypergraph SIS model

The spectral threshold for the mean-field SIS epidemic on a hypergraph whose hyperedges fall
into `K` categories, each with its own infection function
(`Domains.Biology.Epidemiology.PartitionedHypergraphSIS.field`):

* `partitioned_hypergraph_sis_local_stability`: if `λ(∑ₖ fₖ'(0) W⁽ᵏ⁾) β / δ < 1`, where `λ` is
  the largest eigenvalue and `W⁽ᵏ⁾` the co-membership matrix of category `k`, then the
  disease-free state `p = 0` is locally asymptotically stable in the sense of the repository
  page: solutions with values in `[0, 1]ⁿ` that start close enough to `0` in the Euclidean norm
  tend to `0`.
-/

public section

namespace WantedExt.Biology.Epidemiology.PartitionedHypergraphSISLocalStabilityWanted

open Filter Topology Domains.Biology.Epidemiology.PartitionedHypergraphSIS
  MathlibExt.Analysis.ODE

/-- **Partitioned hypergraph SIS: local stability.** Let `E` be a hypergraph on a finite
nonempty set `V` of nodes whose hyperedges are split into `K` categories by `c`, with
co-membership matrices `W⁽ᵏ⁾` (`coMembership E c k`). Let `f k` be the infection function of
category `k`, with `f k 0 = 0` and `f k` continuously differentiable on `[0, ε)` for some
`ε > 0`, let `β > 0` be the infection rate and `δ > 0` the recovery rate. If
$$\lambda\Big(\sum_{k} f_k'(0)\, W^{(k)}\Big)\, \frac{\beta}{\delta} < 1,$$
where `λ` is the largest eigenvalue of the symmetric matrix `∑ₖ fₖ'(0) W⁽ᵏ⁾`
(`weightedCoMembership`, symmetric by `isHermitian_weightedCoMembership`) and `fₖ'(0)` is the
derivative of `f k` at `0` within `[0, ∞)`, then there is `γ > 0` such that every solution `p`
on `[0, ∞)` of the mean-field equations
`ṗᵢ = β ∑ₖ ∑ₕ I⁽ᵏ⁾ᵢₕ fₖ(∑ⱼ pⱼ I⁽ᵏ⁾ⱼₕ) (1 - pᵢ) - δ pᵢ` (`field`) with values in `[0, 1]ⁿ`
and Euclidean norm `‖p(0)‖ < γ` satisfies `‖p(t)‖ → 0` as `t → ∞`.

The following readings are introduced here. The infection functions are real functions on `ℝ`;
only their values on `[0, ∞)` enter, since the arguments `∑ⱼ pⱼ I⁽ᵏ⁾ⱼₕ` are nonnegative for
states in `[0, 1]ⁿ`. The page also takes the infection functions with values in `[0, ∞)`; that
condition is not assumed here. A solution has a derivative within `[0, ∞)` at every time `t ≥ 0`
(`IsForwardIntegralCurve`), and only solutions with values in `[0, 1]ⁿ` for all `t ≥ 0` are
considered, as `pᵢ(t)` approximates a probability. Local asymptotic stability is the page's
notion: initial states close to `0` give solutions tending to `0`; Lyapunov stability is not part
of it. The set of nodes is nonempty, so that the largest eigenvalue is defined.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`epidemics-on-networks/epidemics-on-random-graphs/sis-epidemics-on-hypergraphs/`
`partitioned-hypergraph-sis-local-stability.md`, which credits D. J. Higham and
H.-L. de Kergorlay, *Epidemics on hypergraphs: spectral thresholds for extinction*, Proceedings of
the Royal Society A 477 (2021) 20210232 (Eqs. (3.1), (3.2), (4.1), Theorem 6.2),
https://doi.org/10.1098/rspa.2021.0232. -/
theorem_wanted partitioned_hypergraph_sis_local_stability
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {K : ℕ}
    (E : Finset (Finset V)) (c : Finset V → Fin K) (f : Fin K → ℝ → ℝ) (β δ : ℝ)
    (hβ : 0 < β) (hδ : 0 < δ) (hf0 : ∀ k, f k 0 = 0)
    (hf : ∀ k, ∃ ε > 0, ContDiffOn ℝ 1 (f k) (Set.Ico 0 ε))
    (hthreshold : (isHermitian_weightedCoMembership E c
        fun k => derivWithin (f k) (Set.Ici 0) 0).lambdaMax * (β / δ) < 1) :
    ∃ γ > 0, ∀ p : ℝ → V → ℝ, IsForwardIntegralCurve (field E c f β δ) p →
      (∀ t, 0 ≤ t → ∀ i, p t i ∈ Set.Icc (0 : ℝ) 1) →
      Real.sqrt (∑ i, p 0 i ^ 2) < γ →
      Tendsto (fun t => Real.sqrt (∑ i, p t i ^ 2)) atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.PartitionedHypergraphSISLocalStabilityWanted

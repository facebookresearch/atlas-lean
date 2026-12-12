/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fuzzy k-nearest-neighbour graph of spike waveforms

Lee et al. (2021) build a fuzzy `k`-nearest-neighbour graph on normalized, trough-aligned
average extracellular action-potential waveforms of single units, with a metric `d` on waveform
space. For each unit `i` with `k` nearest neighbours, write `ρᵢ` for the least positive distance
from `xᵢ` to one of its neighbours. If at least one neighbour lies at positive distance and fewer
than `log₂ k` neighbours lie within distance `ρᵢ` (which forces `k ≥ 3`: the neighbour at
distance `ρᵢ` is one of them, so `1 < log₂ k`), the function
`σ ↦ ∑ exp(-max(0, d(xᵢ,xⱼ) - ρᵢ)/σ)` over the `k` neighbours increases strictly and continuously
on `(0, ∞)` from the number of neighbours within distance `ρᵢ` (as `σ → 0⁺`) towards `k`
(as `σ → ∞`), so a unique `σᵢ > 0` makes it equal `log₂ k`. Directed edge weights
`a_{ij} = exp(-max(0, d(xᵢ,xⱼ) - ρᵢ)/σᵢ)` for `xⱼ` among the `k` neighbours of `xᵢ` (and `0`
otherwise) are symmetrized by the probabilistic union `B = A + Aᵀ - A ∘ Aᵀ`,
`b_{ij} = 1 - (1 - a_{ij})(1 - a_{ji})`; then `B` is symmetric with entries in `[0, 1]`,
`b_{ij} ≥ max(a_{ij}, a_{ji})`, and every point is joined to at least one other point, a nearest
neighbour at positive distance, by an edge of weight `1`.

`exists_unique_localScale_and_fuzzyGraph` is proved in
`Domains.Biology.Neuroscience.FuzzyKnnSpikeGraphExistsUniqueLocalScaleAndFuzzyGraph`.
`localScale_properties_and_fuzzyGraph_bounds` states the properties derived here:
the existence and uniqueness of `σᵢ` with the monotonicity, continuity and limits behind it, the
entries of `B` in `[0, 1]`, and `b_{ij} ≥ max(a_{ij}, a_{ji})`.

The neighbour sets below are the page's `k`-nearest sets, recorded as `k`-element finsets; the
conclusions use only the listed hypotheses. Waveform space is any pseudometric space, so duplicate
waveforms at distance `0` are allowed. Not recorded as formal claims: the remark that `B` need
not be connected (two well-separated groups can keep all `k` neighbours in-group), the remark
that without the count hypothesis the scale need not exist (equal positive neighbour distances
make the sum identically `k`), and the downstream Louvain community detection and display
embedding, which are applications rather than statements about the construction.

Sources: E. K. Lee, H. Balasubramanian, A. Tsolias, S. U. Anakwe, M. Medalla, K. V. Shenoy and
C. Chandrasekaran, "Non-linear dimensionality reduction on extracellular waveforms reveals cell
type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, PMCID PMC8452311: Appendix 1, "UMAP dimensionality
reduction", "Graph construction", and Appendix 1, "Louvain method for community detection", for
the formulas; the legend of Figure 2 and, in the Materials and methods, "A step-by-step guide to
UMAP and Louvain clustering in WaveMAP" (Figure 2A–ii.b, ii.d and ii.e) for the weights in
`[0, 1]`, the symmetry of `B` and the weight-`1` edge. Appendix 1 writes the edge weight as a sum
over neighbours; the per-edge form above is the one the legend of Figure 2 describes and the one
used to build `A`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Domains.Biology.Neuroscience.FuzzyKnnSpikeGraphExistsUniqueLocalScaleAndFuzzyGraph

@[expose] public section

namespace WantedExt.Biology.FuzzyKnnSpikeGraphWanted

open Filter Topology

/-- **The local scales and the bounds of the fuzzy k-nearest-neighbour graph of spike
waveforms.** Let `xᵢ` be waveforms in a pseudometric space, each with a set of `k` neighbours,
let `ρᵢ = min {d(xᵢ, xⱼ) : xⱼ a neighbour of xᵢ, d(xᵢ, xⱼ) > 0}`, and assume that every point
has a neighbour at positive distance and that fewer than `log₂ k` of its neighbours lie within
distance `ρᵢ`; then `k ≥ 3`, since the neighbour at distance `ρᵢ` is one of those within distance
`ρᵢ`, so that `1 < log₂ k`. Then at each `i` the function
`σ ↦ ∑ⱼ exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σ)` over the neighbours of `xᵢ` is strictly increasing and
continuous on `(0, ∞)`, tends to the number of neighbours within distance `ρᵢ` as `σ → 0⁺` and to
`k` as `σ → ∞`, and takes the value `log₂ k` at a unique `σᵢ > 0`. For any scales `σᵢ > 0`
solving these equations, with `a_{ij}` and `B = A + Aᵀ - A ∘ Aᵀ` as in
`exists_unique_localScale_and_fuzzyGraph`, every entry of `B` lies in `[0, 1]` and
`b_{ij} ≥ max(a_{ij}, a_{ji})`.

Derived here, not stated in the source: E. K. Lee et al., "Non-linear dimensionality reduction on
extracellular waveforms reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, Appendix 1, "UMAP dimensionality reduction", "Graph
construction", set `σᵢ` "such that" the equation holds, without stating that it has a solution or
a unique one, and state no bounds on the entries of `B`. -/
public theorem_wanted localScale_properties_and_fuzzyGraph_bounds
    {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N)) (k : ℕ)
    (hcard : ∀ i, (nbrs i).card = k)
    (hpos : ∀ p, (posNbrs x nbrs p).Nonempty)
    (hcount : ∀ p, (((nbrs p).filter
      (fun j => dist (x p) (x j) ≤ localScale x nbrs p (hpos p))).card : ℝ) <
      Real.logb 2 (k : ℝ)) :
    (∀ i, StrictMonoOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)))
    ∧ (∀ i, ContinuousOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)))
    ∧ (∀ i, Tendsto (scaleSum x nbrs i (hpos i)) (𝓝[>] (0 : ℝ))
        (𝓝 ((((nbrs i).filter
          (fun j => dist (x i) (x j) ≤ localScale x nbrs i (hpos i))).card : ℝ))))
    ∧ (∀ i, Tendsto (scaleSum x nbrs i (hpos i)) atTop (𝓝 (k : ℝ)))
    ∧ (∀ i, ∃! σ : ℝ, 0 < σ ∧ scaleSum x nbrs i (hpos i) σ = Real.logb 2 (k : ℝ))
    ∧ (∀ σ : Fin N → ℝ,
        (∀ i, 0 < σ i ∧ scaleSum x nbrs i (hpos i) (σ i) = Real.logb 2 (k : ℝ)) →
        (∀ p q, fuzzyGraph x nbrs hpos σ p q ∈ Set.Icc (0 : ℝ) 1)
        ∧ ∀ p q, max (dirMatrix x nbrs hpos σ p q) (dirMatrix x nbrs hpos σ q p) ≤
            fuzzyGraph x nbrs hpos σ p q)

end WantedExt.Biology.FuzzyKnnSpikeGraphWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TwoPoint
public import MathlibExt.Probability.PercolationLocality.ClusterWitness

/-! # Cluster-volume tail events and positive association -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation StatMech MeasureTheory Filter Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V)

/-- **Large component.** The component of $x$ contains at least $n$ vertices if it contains a
finite witness of that cardinality or larger. Infinite components meet every finite threshold.

Source: Local definition for the two-cluster bound used in the unimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1.1, Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def LargeComponent (x : V) (n : ℕ) : Prop :=
  ∃ T : Finset V, n ≤ T.card ∧ ∀ z ∈ T, G.Reachable x z

/-- **Cluster-volume tail event.** The root's component of the open subgraph has at least
$n$ vertices.

Source: Local definition for the two-cluster bound used in the unimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1.1, Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def largeCluster (x : V) (n : ℕ) : Set (Sym2 V → Bool) :=
  {ω | LargeComponent (openSubgraph G ω) x n}

/-- **Transfer of component size.** If two vertices in a larger graph are connected and the
smaller graph has at least $n$ vertices connected to the first, the larger graph has at
least $n$ connected to the second.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem LargeComponent.transfer {H : SimpleGraph V} {x y : V} {n : ℕ} (h : LargeComponent G x n)
    (hGH : G ≤ H) (hxy : H.Reachable x y) : LargeComponent H y n := by
  obtain ⟨T, hc, hr⟩ := h
  exact ⟨T, hc, fun z hz => hxy.symm.trans ((hr z hz).mono hGH)⟩

/-- **Measurability of the cluster-volume tail.** On any countable graph the event of having
at least $n$ vertices in a fixed open cluster is measurable.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurableSet_largeCluster [Countable V] (x : V) (n : ℕ) :
    MeasurableSet (largeCluster G x n) := measurable_clusterWitness G x (fun T => n ≤ T.card)

/-- **Two large clusters are positively correlated.** For countable Bernoulli bond percolation,
the probability that both specified roots $x,y$ have large clusters is at least the product of
the individual probabilities, regardless of whether they are connected.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem largeCluster_harris [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (x y : V) (n : ℕ) :
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    μ.real (largeCluster G x n) * μ.real (largeCluster G y n) ≤
      μ.real (largeCluster G x n ∩ largeCluster G y n) :=
  clusterWitness_harris G p hp x y (fun T => n ≤ T.card) (fun T => n ≤ T.card)

end MathlibExt.Probability.PercolationLocality

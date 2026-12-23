/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.MultilayerDomination

@[expose] public section

namespace SimpleGraph

open Cslib.Complexity.MultilayerDomination

/-- **Minimum dominating sets across layers.** For a finite indexed family of finite simple
undirected graphs with possibly overlapping vertex sets, select vertices from their union so
that in each layer every vertex is selected or has a selected neighbour in that layer.
The least possible size lies between the maximum and the sum of the individual domination
numbers. Identical layers attain the maximum bound and pairwise disjoint vertex sets attain
the sum bound. Repetitions count separately; the empty maximum and sum are zero.

If all layers have the same $n$ vertices, $n ≥ d + 1$, and for each vertex every set of $d$
other vertices occurs as its exact neighbourhood in some layer, the minimum is at least $n-d$.

Computing a minimum set is NP-hard both for two layers each consisting of disjoint cycles and
at most one star, and for three layers each a forest. Here every NP language reduces in
polynomial time to comparing the minimum with a supplied upper bound, with all outputs valid
restricted instances encoded by vertex masks and adjacency matrices.

Source: ATLAS roadmap, *Size bounds and hardness of minimum dominating sets for multilayer
networks* (bounds, many layers and hardness), which gives the explicit neighbourhood condition
and credits [J. C. Nacher, M. Ishitsuka, S. Miyazaki and T. Akutsu, *Finding and analysing the
minimum set of driver nodes required to control multilayer networks*, Scientific Reports 9
(2019), Propositions 1–2 and Theorems 3–4][nacher2019multilayer] (not read; unverified).
The encoding is chosen here. -/
public theorem_wanted multilayerDomination_bounds_and_hardness :
    (∀ {ι V : Type*} [Fintype ι] (L : ι → Layer V),
      let γ := fun i => (L i).graph.dominationNumber
      let s := multilayerDominationNumber L
      Finset.univ.sup γ ≤ s ∧ s ≤ ∑ i, γ i ∧
      ((∀ i j, L i = L j) → s = Finset.univ.sup γ) ∧
      (Pairwise (fun i j => Disjoint (L i).vertices (L j).vertices) → s = ∑ i, γ i)) ∧
    (∀ {ι V : Type*} [Finite ι] [Fintype V] (L : ι → Layer V) (d : ℕ),
      d + 1 ≤ Fintype.card V → (∀ i, (L i).vertices = Finset.univ) →
      (∀ (v : V) (S : Finset V), v ∉ S → S.card = d →
        ∃ i, ((L i).graph.map Subtype.val).neighborSet v = ↑S) →
      Fintype.card V - d ≤ multilayerDominationNumber L) ∧
    IsHard 2 IsCyclesAndAtMostOneStar ∧ IsHard 3 (fun G => G.IsAcyclic)

end SimpleGraph

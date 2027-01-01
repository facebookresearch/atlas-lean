/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance

/-!
# Breakpoint distance and double distance of multichromosomal genomes

A gene has two extremities, and a genome on `n` genes is a set of adjacencies (unordered pairs of
extremities) in which every extremity lies in at most one adjacency; an extremity in no adjacency
is a telomere. As in `Domains.Biology.ComputationalBiology.SigmaKDoubleDistance` and
`CSLibExt.Complexity.NPComplete.DCJMedianDefs`, gene `g` has extremities `2g` and `2g + 1`, a
genome is a simple graph on `Fin (2 * n)` in which each vertex has at most one neighbour
(`IsGenome`), and the chromosomes are the components after joining the two extremities of each
gene, so linear and circular chromosomes may both occur (a mixed genome). A circular genome has no
telomeres (`HasLayout .circular`).

The breakpoint distance of genomes `Π` and `Γ` on the same `n` genes is
`d_BP(Π, Γ) = n - a(Π, Γ) - e(Π, Γ) / 2`, where `a` counts the common adjacencies and `e` the
common telomeres. An all-duplicates genome `Δ` lives on `2n` genes, two copies of each gene
(the copy convention of `SigmaKDoubleDistance.forgetCopy`); a doubled genome `Π ⊕ Π` of an
ordinary genome `Π` replaces each adjacency `xy` of `Π` by either `x₁y₁, x₂y₂` or `x₁y₂, x₂y₁`
and keeps both copies of each telomere as telomeres (`SigmaKDoubleDistance.resolved`), and the
double distance is `d_BP(Δ, Π) = min d_BP(Δ, Π ⊕ Π)` over the doubled genomes of `Π`.

`IsGenomeList` describes a genome by a list of its adjacencies `(x, y)` with `x < y`, read with
`Cslib.Complexity.Karp.edgeGraph`.

Source: E. Tannier, C. Zheng and D. Sankoff, "Multichromosomal median and halving problems under
different genomic distances", BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120
(breakpoint distance and double distance in the Background section).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BreakpointMedianHalving

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open Cslib.Bioinformatics.SigmaKDoubleDistance
open Cslib.Complexity.Karp (edgeGraph)

/-- The breakpoint distance of genomes `A` and `B` on the same `N` genes (graphs on the `2N`
extremities): `N` minus the number of adjacencies of both, minus half the number of extremities
that are telomeres of both. -/
noncomputable def breakpointDistance {N : ℕ} (A B : SimpleGraph (Fin (2 * N))) : ℚ :=
  N - Nat.card (A ⊓ B).edgeSet - (Nat.card {v // IsTelomere A v ∧ IsTelomere B v} : ℚ) / 2

/-- The double distance of an all-duplicates genome `D` on `2n` genes and a genome `G` on `n`
genes: the least breakpoint distance from `D` to a doubled genome `resolved G c` of `G`, over all
choices `c` of the parallel or switched pair of copies for each adjacency of `G`. -/
noncomputable def doubleDistance {n : ℕ} (D : SimpleGraph (Fin (2 * (2 * n))))
    (G : SimpleGraph (Fin (2 * n))) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty fun c : Resolution n => breakpointDistance D (resolved G c)

/-- The list `l` describes a genome on `n` genes with the chromosome layout `layout`: it lists
each adjacency once as `(x, y)` with `x < y < 2n`, its graph `edgeGraph (2 * n) l` on the `2n`
extremities has every extremity in at most one adjacency, and that graph has the layout
`layout`. -/
def IsGenomeList (layout : Layout) (n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  IsAdjacencyList (2 * n) l ∧ IsGenome (edgeGraph (2 * n) l) ∧
    HasLayout layout (edgeGraph (2 * n) l)

end Domains.Biology.ComputationalBiology.BreakpointMedianHalving

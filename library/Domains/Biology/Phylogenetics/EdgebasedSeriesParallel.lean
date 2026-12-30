/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GeneralizedSeriesParallel

/-!
# Edgebased graphs in the two-leaf convention

The original phylogenetic definition requires at least two leaves. On that domain, the
three-operation characterization of generalized series-parallel graphs identifies them
with loopless edgebased graphs.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.EdgebasedSeriesParallel

open Multigraph

variable {α : Type*} [DecidableEq α] {V : Finset α} {E : Multiset (Sym2 α)}

/-- A finite graph has at least two leaves when its vertex set contains two distinct labels of
degree one. Incidence is counted with multiplicity: each incident copy counts once and each
loop at the vertex contributes one more to account for its second end.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §§2.1 and 3.1. -/
def HasTwoLeaves (V : Finset α) (E : Multiset (Sym2 α)) : Prop :=
  let degree (x : α) := (E.filter fun e ↦ x ∈ e).card + E.count s(x, x)
  ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ degree x = 1 ∧ degree y = 1

/-- In the original two-leaf convention a finite graph is edgebased when it has two distinct
leaves and some execution of leaf shrinking reaches a single non-loop edge. This requires a
connected graph with at least two vertices, properties already forced by a successful reduction.
On a proper unrooted phylogenetic network the leaves are the labelled taxa.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §3.1, Definition 3. -/
def IsEdgebased (V : Finset α) (E : Multiset (Sym2 α)) : Prop :=
  HasTwoLeaves V E ∧ ReducesToEdge true V E

/-- For a finite graph with at least two distinct degree-one vertices, generalized series-parallel
is equivalent to loopless and edgebased in the two-leaf convention. Both sides require the graph
to reduce to a single edge and hence imply connectivity.
Sources: Fischer et al., *Classes of treebased networks*, arXiv:1810.06844v4, §3.2.1, Corollary 1,
on the domain of §3.1, Definition 3. -/
theorem isGeneralizedSeriesParallel_iff_loopless_edgebased (hleaves : HasTwoLeaves V E) :
    IsGeneralizedSeriesParallel V E ↔ (∀ e ∈ E, ¬e.IsDiag) ∧ IsEdgebased V E := by
  rw [isGeneralizedSeriesParallel_iff]
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨hl, hleaves, hr⟩, fun ⟨hl, _, hr⟩ ↦ ⟨hl, hr⟩⟩

end Domains.Biology.Phylogenetics.EdgebasedSeriesParallel

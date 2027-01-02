/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProductBondPercolation
public import MathlibExt.Probability.CorrelationInequalities.InfiniteHarris
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Approximating the two-point connection event by finite edge windows -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **Connection in an edge window.** This event consists of the bond configurations in which
$x$ can reach $y$ using open graph edges in the finite set $F$ of unordered vertex pairs.

Source: Local definition for the two-point estimate on growing graphs; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def windowConnection (F : Finset (Sym2 V)) (x y : V) : Set (Sym2 V → Bool) :=
  {ω | (openSubgraph G ω ⊓ fromEdgeSet (F : Set (Sym2 V))).Reachable x y}

private theorem open_mono {ω ω' : Sym2 V → Bool} (h : ω ≤ ω') :
    openSubgraph G ω ≤ openSubgraph G ω' := by
  apply inf_le_inf_right
  apply fromEdgeSet_mono
  intro e he
  change ω e = true at he
  have hle := h e
  rw [he] at hle
  exact le_antisymm (Bool.le_true _) hle

/-- **Window connection is increasing.** Opening additional bonds preserves every connection that
uses only the finite window $F$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem windowConnection_increasing (F : Finset (Sym2 V)) (x y : V) :
    StatMech.IsIncreasing (windowConnection G F x y) := by
  intro ω ω' h hxy
  exact hxy.mono (inf_le_inf_right _ (open_mono G h))

/-- **Window dependence.** Changing a bond outside the finite edge window $F$ cannot change the
window connection event.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem windowConnection_dependsOn (F : Finset (Sym2 V)) (x y : V) :
    StatMech.DependsOn (windowConnection G F x y) (F : Set (Sym2 V)) := by
  intro ω ω' h
  have heq : openSubgraph G ω ⊓ fromEdgeSet (F : Set (Sym2 V)) =
      openSubgraph G ω' ⊓ fromEdgeSet (F : Set (Sym2 V)) := by
    ext a b
    simp only [openSubgraph, inf_adj, fromEdgeSet_adj, Set.mem_ofPred_eq]
    by_cases hm : s(a, b) ∈ F
    · rw [h _ hm]
    · simp [hm]
  simp only [windowConnection, Set.mem_ofPred_eq, heq]

/-- **Exhaustion of connection by finite windows.** The event that $y$ belongs to the open
cluster of $x$ is the union of connection events over all finite edge windows.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem iUnion_windowConnection (x y : V) :
    (⋃ F : Finset (Sym2 V), windowConnection G F x y) = {ω | y ∈ gcluster G ω x} := by
  classical
  ext ω
  constructor
  · rintro ⟨_, ⟨F, rfl⟩, h⟩
    exact h.mono inf_le_left
  · rintro ⟨w⟩
    apply Set.mem_iUnion.mpr
    refine ⟨w.edges.toFinset, ⟨w.transfer _ (fun e he => ?_)⟩⟩
    rw [edgeSet_inf, edgeSet_fromEdgeSet]
    have hG := w.edges_subset_edgeSet he
    exact ⟨hG, List.mem_toFinset.mpr he, (openSubgraph G ω).edgeSet_subset_compl_diagSet hG⟩

/-- **Window monotonicity.** Enlarging the finite edge window $F$ can only add connections.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem windowConnection_mono (x y : V) : Monotone (fun F => windowConnection G F x y) :=
  fun _ _ h _ hw => hw.mono (inf_le_inf_left _ (fromEdgeSet_mono h))

attribute [inherit_doc windowConnection] windowConnection.eq_1
/-- **Open subgraph equation.** For a bond field $\omega$, intersect the graph of pairs with
$\omega(e)=1$ with the ambient graph. Nonedges of the ambient graph are never retained.

Source: Local defining equation for the open-bond model of [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§1)][Hutchcroft2020LocalityExponentialGrowth]. -/
add_decl_doc MathlibExt.Probability.ProductBondPercolation.openSubgraph.eq_1

end MathlibExt.Probability.PercolationLocality

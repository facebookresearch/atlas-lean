/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DefectiveListColoring

/-!
# Defective colourings with a common palette

Specialise defective list colouring to the full palette at every vertex and a uniform
allowance. For locally finite graphs the condition can be read using the neighbour count in
`SimpleGraph.exists_defectiveColoring`.
-/

namespace SimpleGraph

variable {V : Type*} {k : ℕ} (G : SimpleGraph V)

/-- **Defective colouring.** Let $G$ be a simple graph and $d,k$ be natural numbers. A map
$c : V(G) \to \{1, \ldots, k\}$ is $d$-defective if each vertex has at most $d$ neighbours
of its own colour. For $d = 0$ this says exactly that adjacent vertices have different
colours, so the $0$-defective maps are the proper colourings (derived here).
Colours are indexed from zero in Lean, and some may be unused. For
$k = 0$ a map exists only if the vertex set is empty, when the condition is vacuous.
Neither connectivity nor vertex identifiers enter the definition.

Source: [F. Kuhn, *Weak Graph Colorings: Distributed Algorithms and Applications*
(SPAA 2009, author's copy, Definition 1.1, p. 1, and Lemma 4.1, p. 3)][kuhn2009weak].
Definition 1.1 gives the defect as a maximum. Here $d$ is an upper bound on the degrees
within colour classes, as in Lemma 4.1.
Allowing infinite graphs and empty palettes is a convention here. For the separate existence
bound Kuhn (§1, p. 2, reference 18) credits L. Lovász, *On decomposition of graphs*,
Studia Sci. Math. Hungar. 1 (1966), pp. 237-238 (not read; unverified). -/
@[expose] public def IsDefectiveColoring (d : ℕ) (c : V → Fin k) : Prop :=
  G.IsDefectiveListColoring (fun _ => Finset.univ) (fun _ _ => d) c

public lemma isDefectiveColoring_iff [G.LocallyFinite] (d : ℕ) (c : V → Fin k) :
    G.IsDefectiveColoring d c ↔ ∀ v,
      ((G.neighborFinset v).filter fun u => c u = c v).card ≤ d := by
  simp only [IsDefectiveColoring, IsDefectiveListColoring, Finset.mem_univ, implies_true,
    true_and]
  refine forall_congr' fun v => ?_
  have h : {u | G.Adj v u ∧ c u = c v} =
      (↑((G.neighborFinset v).filter fun u => c u = c v) : Set V) := by
    ext u
    simp
  rw [h, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

public lemma isDefectiveColoring_zero_iff (c : V → Fin k) :
    G.IsDefectiveColoring 0 c ↔ ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w := by
  simp only [IsDefectiveColoring, IsDefectiveListColoring, Finset.mem_univ, implies_true,
    true_and, Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem,
    Set.mem_ofPred_eq, not_and]
  exact forall_congr' fun v => forall_congr' fun w => imp_congr_right fun _ => ne_comm

end SimpleGraph

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.SafeConjunctiveQueries
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card.Arithmetic
import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition

/-!
# Generalized hypertree decompositions and generalized hypertreewidth

A generalized hypertree decomposition of a finite hypergraph is a tree decomposition whose bags
are each covered by a finite set of hyperedges. Its width is the largest number of hyperedges used
at a node, and generalized hypertreewidth is the least such width. Unlike an ordinary hypertree
decomposition, a generalized hypertree decomposition has no rooted "special condition".

For conjunctive queries, the vertices are the variables and each body atom contributes the set of
variables occurring in that atom. Constants do not contribute vertices, repeated variables count
once, and atoms with the same variable set give the same hyperedge because Mathlib hypergraphs have
sets of hyperedges. A query with no variables therefore has generalized hypertreewidth zero.

## Main results

* `Cslib.Databases.GeneralizedHypertreewidth.generalizedHypertreewidth_isLeast`: the generalized
  hypertreewidth of a finite hypergraph is the least width of its generalized hypertree
  decompositions.
* `Cslib.Databases.ConjunctiveQueries.WithConstants.GHW_strictMono`: the classes `GHW(k)` of
  conjunctive queries of generalized hypertreewidth at most `k` strictly increase with `k`.
  `Cslib.Databases.ConjunctiveQueries.WithConstants.GHW_ssubset_succ` is the source's statement
  `GHW(k) ⊊ GHW(k + 1)` for `k ≥ 1`.

## Implementation notes

The query with an empty head and a body atom `R(xᵢ, xⱼ)` for all `i, j < 2(k + 1)` lies in
`GHW(k + 1)` but not in `GHW(k)`. A single tree node labelled by the `k + 1` atoms `R(x₂ᵢ, x₂ᵢ₊₁)`
covers all its variables. Conversely, a generalized hypertree decomposition of it is a tree
decomposition of the complete graph on its variables, so some bag contains all `2(k + 1)` of them
(`SimpleGraph.TreeDecomposition.exists_bag_superset`), and covering that bag takes at least `k + 1`
hyperedges, each of at most two variables.

## References

* [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*
  (Definition 18.1, p. 152; the hypergraph of a conjunctive query, p. 154; Definitions 22.1 and
  22.2 and the strict hierarchy after them, pp. 183–184)][arenas2022databasetheory]
* [G. Gottlob, Z. Miklós and T. Schwentick, *Generalized hypertree decompositions: NP-hardness and
  tractable variants*][gottlob2009generalized]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.GeneralizedHypertreewidth

open Set

universe u

variable {V : Type u}

/-- A generalized hypertree decomposition of a hypergraph `H` using a finite tree. The structure
does not require `H.vertexSet` to be finite. It has a vertex bag `χ(s) ⊆ V(H)` at every tree node,
and a finite set `λ(s) ⊆ E(H)` of hyperedges at every node. Every hyperedge lies in a bag, the
nodes whose bags contain a fixed vertex are preconnected, and each bag is contained in the union of
the hyperedges in its label.

`Preconnected` expresses the source's running-intersection condition and lets a vertex that occurs
in no bag satisfy it vacuously. The tree itself is nonempty because it is a `SimpleGraph.IsTree`.
There is no root and no special condition: omitting that extra condition is what makes the
decomposition generalized.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
Definition 22.1, pp. 183–184. -/
structure GeneralizedHypertreeDecomposition (H : Hypergraph V) where
  /-- The number of tree nodes. -/
  nodeCount : ℕ
  /-- The finite decomposition tree. -/
  tree : SimpleGraph (Fin nodeCount)
  /-- The decomposition graph is a tree. -/
  isTree : tree.IsTree
  /-- The vertex bag `χ(s)` at each tree node. -/
  bag : Fin nodeCount → Set V
  /-- Every bag contains only vertices of the hypergraph. -/
  bag_subset_vertexSet : ∀ s, bag s ⊆ H.vertexSet
  /-- The finite set `λ(s)` of hyperedges covering the bag at each tree node. -/
  edgeCover : Fin nodeCount → Finset (Set V)
  /-- Every selected covering edge is an edge of the hypergraph. -/
  edgeCover_subset_edgeSet : ∀ s, (edgeCover s : Set (Set V)) ⊆ H.edgeSet
  /-- Every hyperedge is contained in some bag. -/
  edge_subset_bag : ∀ e ∈ H.edgeSet, ∃ s, e ⊆ bag s
  /-- The nodes whose bags contain a fixed vertex satisfy the running-intersection condition. -/
  connected : ∀ v ∈ H.vertexSet, (tree.induce {s | v ∈ bag s}).Preconnected
  /-- Every bag is covered by its selected hyperedges. -/
  bag_subset_sUnion_edgeCover : ∀ s, bag s ⊆ ⋃₀ (edgeCover s : Set (Set V))

namespace GeneralizedHypertreeDecomposition

/-- The width of a generalized hypertree decomposition: the largest number `|λ(s)|` of covering
hyperedges selected at any tree node. The maximum is over the nonempty finite decomposition tree.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
following Definition 22.1, p. 184. -/
def width {H : Hypergraph V} (D : GeneralizedHypertreeDecomposition H) : ℕ :=
  Finset.univ.sup fun s => (D.edgeCover s).card

end GeneralizedHypertreeDecomposition

/-- The set of widths attained by generalized hypertree decompositions of `H`. -/
def widthValues (H : Hypergraph V) : Set ℕ :=
  {k | ∃ D : GeneralizedHypertreeDecomposition H, D.width = k}

private theorem edgeSet_finite {H : Hypergraph V} (hH : H.vertexSet.Finite) : H.edgeSet.Finite :=
  hH.powerset.subset Hypergraph.edgeSet_subset_powerset_vertexSet

private noncomputable def oneNodeDecomposition (H : Hypergraph V) (hH : H.vertexSet.Finite) :
    GeneralizedHypertreeDecomposition H where
  nodeCount := 1
  tree := ⊥
  isTree := .of_subsingleton
  bag := fun _ => ⋃₀ H.edgeSet
  bag_subset_vertexSet := fun _ => Hypergraph.sUnion_edgeSet_subset_vertexSet
  edgeCover := fun _ => (edgeSet_finite hH).toFinset
  edgeCover_subset_edgeSet := by simp
  edge_subset_bag := by
    intro e he
    exact ⟨0, subset_sUnion_of_mem he⟩
  connected := by
    intro v hv
    exact .of_subsingleton
  bag_subset_sUnion_edgeCover := by simp

private theorem widthValues_nonempty (H : Hypergraph V) (hH : H.vertexSet.Finite) :
    (widthValues H).Nonempty :=
  ⟨(oneNodeDecomposition H hH).width, oneNodeDecomposition H hH, rfl⟩

/-- **Generalized hypertreewidth.** The generalized hypertreewidth of a finite hypergraph is the
least width attained by one of its generalized hypertree decompositions.

The definition also applies to hypergraphs with infinitely many vertices, but leastness is asserted
here only for finite hypergraphs, as in the source. A one-node decomposition shows that the set of
attained widths is nonempty in that case. For the empty hypergraph, an empty bag and empty edge
cover attain width zero.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
following Definition 22.1, p. 184. -/
noncomputable def generalizedHypertreewidth (H : Hypergraph V) : ℕ :=
  sInf (widthValues H)

/-- Generalized hypertreewidth is the least width attained by a generalized hypertree decomposition
of a finite hypergraph. -/
theorem generalizedHypertreewidth_isLeast (H : Hypergraph V) (hH : H.vertexSet.Finite) :
    IsLeast (widthValues H) (generalizedHypertreewidth H) := by
  refine ⟨Nat.sInf_mem (widthValues_nonempty H hH), ?_⟩
  intro k hk
  exact Nat.sInf_le hk

end Cslib.Databases.GeneralizedHypertreewidth

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

open Set Cslib.Databases.GeneralizedHypertreewidth

/-- The hypergraph `H_q` of a conjunctive query `Q`: its vertices are exactly the variables in the
head or body, and its hyperedges are the sets of variables occurring in body atoms. Constants
contribute no vertices, repeated variables count once, and equal variable sets from different atoms
collapse to one hyperedge. Its vertex and per-atom edge sets agree with `Query.hypergraphVertices`
and `Query.hypergraphEdges` from `WantedExt.ComputerScience.QueryHypergraphWanted`.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022), the
definition preceding Definition 18.4, p. 154. -/
def Query.hypergraph (Q : Query) : Hypergraph ℕ where
  vertexSet := Q.varOrder.toFinset
  edgeSet := {e | ∃ a ∈ Q.body, e = (a.2.flatMap Term.vars).toFinset}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨a, ha, rfl⟩ v hv
    simp only [Finset.mem_coe, List.mem_toFinset] at hv ⊢
    simp only [Query.varOrder, List.mem_dedup, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, hv⟩)

/-- The generalized hypertreewidth of a conjunctive query is the generalized hypertreewidth of its
associated hypergraph. Isolated query variables need not occur in a bag, because the
running-intersection condition is `Preconnected` and therefore holds vacuously for an empty set of
tree nodes. A query with no variables has width zero. -/
noncomputable def Query.generalizedHypertreewidth (Q : Query) : ℕ :=
  Cslib.Databases.GeneralizedHypertreewidth.generalizedHypertreewidth Q.hypergraph

/-- `GHW(k)` is the class of conjunctive queries of generalized hypertreewidth at most `k`. -/
def GHW (k : ℕ) : Set Query :=
  {Q | Q.generalizedHypertreewidth ≤ k}

/-- The query with an empty head and a body atom `R(xᵢ, xⱼ)`, for the relation `R` named `0`, for
all `i, j < n`. Its hyperedges are the sets `{i, j}` with `i, j < n`, singletons included. -/
private def cliqueQuery (n : ℕ) : Query where
  head := []
  body := (List.range n).flatMap fun i => (List.range n).map fun j => (0, [.var i, .var j])

private theorem mem_edgeSet_cliqueQuery {n : ℕ} {e : Set ℕ} :
    e ∈ (cliqueQuery n).hypergraph.edgeSet ↔ ∃ i < n, ∃ j < n, e = {i, j} := by
  simp only [Query.hypergraph, cliqueQuery, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩
    exact ⟨i, hi, j, hj, by simp [Term.vars]⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, ⟨i, hi, j, hj, rfl⟩, by simp [Term.vars]⟩

private theorem encard_le_two_of_mem_edgeSet_cliqueQuery {n : ℕ} {e : Set ℕ}
    (he : e ∈ (cliqueQuery n).hypergraph.edgeSet) : e.encard ≤ 2 := by
  obtain ⟨i, -, j, -, rfl⟩ := mem_edgeSet_cliqueQuery.mp he
  exact (Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton, one_add_one_eq_two])

private theorem exists_mem_bag_cliqueQuery {n : ℕ}
    (D : GeneralizedHypertreeDecomposition (cliqueQuery n).hypergraph) {i j : ℕ} (hi : i < n)
    (hj : j < n) : ∃ s, i ∈ D.bag s ∧ j ∈ D.bag s := by
  obtain ⟨s, hs⟩ := D.edge_subset_bag _ (mem_edgeSet_cliqueQuery.mpr ⟨i, hi, j, hj, rfl⟩)
  exact ⟨s, hs (Set.mem_insert i _), hs (Set.mem_insert_of_mem i (Set.mem_singleton j))⟩

/-- A generalized hypertree decomposition of `cliqueQuery n`, read as a tree decomposition of the
complete graph on `Fin n` with the same tree and bags. -/
private def toTreeDecomposition {n : ℕ}
    (D : GeneralizedHypertreeDecomposition (cliqueQuery n).hypergraph) :
    (⊤ : SimpleGraph (Fin n)).TreeDecomposition where
  ι := Fin D.nodeCount
  T := D.tree
  isTree := D.isTree
  bag s := {x | (x : ℕ) ∈ D.bag s}
  cover x := (exists_mem_bag_cliqueQuery D x.isLt x.isLt).imp fun _ => And.left
  edge_mem u v _ := exists_mem_bag_cliqueQuery D u.isLt v.isLt
  coherent t₁ t₃ t₂ p hp ht₂ x hx := by
    obtain ⟨hx₁, hx₃⟩ := hx
    obtain ⟨w⟩ := D.connected _ (D.bag_subset_vertexSet t₁ hx₁) ⟨t₁, hx₁⟩ ⟨t₃, hx₃⟩
    let q : D.tree.Walk t₁ t₃ := w.map (SimpleGraph.Embedding.induce _).toHom
    have hpq : p = q.toPath := congrArg Subtype.val
      ((D.isTree.isAcyclic.subsingleton_path t₁ t₃).elim ⟨p, hp⟩ q.toPath)
    have hq : t₂ ∈ q.support := q.support_toPath_subset_support (hpq ▸ ht₂)
    have hsupp : q.support = w.support.map Subtype.val := SimpleGraph.Walk.support_map _ _
    rw [hsupp, List.mem_map] at hq
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := hq
    exact hs

/-- Every generalized hypertree decomposition of `cliqueQuery (2 * m)` has width at least `m`. -/
private theorem le_width_cliqueQuery (m : ℕ)
    (D : GeneralizedHypertreeDecomposition (cliqueQuery (2 * m)).hypergraph) : m ≤ D.width := by
  obtain ⟨t, ht⟩ := (toTreeDecomposition D).exists_bag_superset Finset.univ (by simp)
  have hsub : (Finset.range (2 * m) : Set ℕ) ⊆ ⋃ e ∈ D.edgeCover t, e := by
    intro x hx
    have hxt : x ∈ D.bag t :=
      ht (Finset.mem_coe.mpr (Finset.mem_univ ⟨x, Finset.mem_range.mp hx⟩))
    simpa only [Set.sUnion_eq_biUnion, Finset.mem_coe] using D.bag_subset_sUnion_edgeCover t hxt
  have hsum : ∑ e ∈ D.edgeCover t, e.encard ≤ (D.edgeCover t).card • 2 :=
    Finset.sum_le_card_nsmul _ _ _ fun e he =>
      encard_le_two_of_mem_edgeSet_cliqueQuery (D.edgeCover_subset_edgeSet t he)
  have h := ((Set.encard_le_encard hsub).trans
    (Finset.set_encard_biUnion_le _ fun e => e)).trans hsum
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, nsmul_eq_mul] at h
  have h' : 2 * m ≤ (D.edgeCover t).card * 2 := by exact_mod_cast h
  have hle : (D.edgeCover t).card ≤ D.width :=
    Finset.le_sup (f := fun s => (D.edgeCover s).card) (Finset.mem_univ _)
  omega

private theorem le_generalizedHypertreewidth_cliqueQuery (m : ℕ) :
    m ≤ (cliqueQuery (2 * m)).generalizedHypertreewidth := by
  obtain ⟨D, hD⟩ := (generalizedHypertreewidth_isLeast (cliqueQuery (2 * m)).hypergraph
    (Finset.finite_toSet _)).1
  exact (le_width_cliqueQuery m D).trans hD.le

/-- `cliqueQuery (2 * m)` has generalized hypertreewidth at most `m`, witnessed by a one-node
decomposition labelled by the `m` hyperedges `{2 * i, 2 * i + 1}`. -/
private theorem generalizedHypertreewidth_cliqueQuery_le (m : ℕ) :
    (cliqueQuery (2 * m)).generalizedHypertreewidth ≤ m := by
  classical
  let C : Finset (Set ℕ) := (Finset.range m).image fun i => {2 * i, 2 * i + 1}
  have hC : ⋃₀ (cliqueQuery (2 * m)).hypergraph.edgeSet ⊆ ⋃₀ (C : Set (Set ℕ)) := by
    rintro x ⟨e, he, hx⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_edgeSet_cliqueQuery.mp he
    have hx' : x < 2 * m := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      omega
    refine ⟨{2 * (x / 2), 2 * (x / 2) + 1}, ?_, ?_⟩
    · exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨x / 2, Finset.mem_range.mpr (by omega), rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  let D : GeneralizedHypertreeDecomposition (cliqueQuery (2 * m)).hypergraph :=
    { nodeCount := 1
      tree := ⊥
      isTree := .of_subsingleton
      bag := fun _ => ⋃₀ (cliqueQuery (2 * m)).hypergraph.edgeSet
      bag_subset_vertexSet := fun _ => Hypergraph.sUnion_edgeSet_subset_vertexSet
      edgeCover := fun _ => C
      edgeCover_subset_edgeSet := by
        rintro - e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        have := Finset.mem_range.mp hi
        exact mem_edgeSet_cliqueQuery.mpr ⟨2 * i, by omega, 2 * i + 1, by omega, rfl⟩
      edge_subset_bag := fun e he => ⟨0, Set.subset_sUnion_of_mem he⟩
      connected := fun _ _ => .of_subsingleton
      bag_subset_sUnion_edgeCover := fun _ => hC }
  have hD : D.width ≤ m :=
    Finset.sup_le fun _ _ => Finset.card_image_le.trans (Finset.card_range m).le
  have hmem : D.width ∈ widthValues (cliqueQuery (2 * m)).hypergraph := ⟨D, rfl⟩
  exact (Nat.sInf_le hmem).trans hD

/-- **Strict generalized-hypertreewidth hierarchy.** The classes `GHW(k)` of conjunctive queries
of generalized hypertreewidth at most `k` strictly increase with `k`: `GHW(j)` is a proper subset
of `GHW(k)` for all natural numbers `j < k`, `j = 0` included.

The source states `GHW(k) ⊊ GHW(k + 1)` for each `k ≥ 1`, without proof; the case `j = 0` is
derived here.

Source: [Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*
(following Definition 22.2, p. 184)][arenas2022databasetheory]. -/
theorem GHW_strictMono : StrictMono GHW := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  refine (Set.ssubset_iff_of_subset fun Q hQ => Nat.le_succ_of_le hQ).mpr
    ⟨cliqueQuery (2 * (k + 1)), generalizedHypertreewidth_cliqueQuery_le (k + 1), fun hQ => ?_⟩
  have hQ' : (cliqueQuery (2 * (k + 1))).generalizedHypertreewidth ≤ k := hQ
  have := le_generalizedHypertreewidth_cliqueQuery (k + 1)
  omega

-- The proof does not use `hk`, the source's range `k ≥ 1`: see `GHW_strictMono`.
set_option linter.unusedVariables false in
/-- The generalized-hypertreewidth classes form a strict hierarchy: `GHW(k)` is a proper subset of
`GHW(k + 1)` for every `k ≥ 1`.

Source: Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022),
following Definition 22.2, p. 184. -/
@[nolint unusedArguments]
public theorem GHW_ssubset_succ (k : ℕ) (hk : 1 ≤ k) : GHW k ⊂ GHW (k + 1) :=
  GHW_strictMono (Nat.lt_add_one k)

end Cslib.Databases.ConjunctiveQueries.WithConstants

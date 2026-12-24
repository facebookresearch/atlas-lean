/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Combinatorics.Graph.ConsistentSubgraphs
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Weighted cophenetic indices, block weights and the tree case

The partial index sums contributions of relevant non-root vertices. The total index also
counts the root. On a phylogenetic tree the difference between the total and the number of
leaf pairs is the sum of their cophenetic depths. Each non-trivial block of a level-1 network
has a unique lowest vertex. A block on $m$ vertices with a root and a lowest vertex has weight
between $m-2$ and $\binom{m}{3}$.

The definitions use the ATLAS page *Weighted total cophenetic index of a phylogenetic
network*, Setting and Definition. The page credits Linda Knüver, Mareike Fischer, Marc Hellmuth
and Kristina Wicke, *The weighted total cophenetic index: A novel balance index for phylogenetic
networks*, Discrete Applied Mathematics 359 (2024), 89–142, Definition B.5 in the numbering
of arXiv:2307.08654v2 (not read; unverified).
-/

public section

namespace Domains.Biology.Phylogenetics.WeightedCophenetic

open Finset FewReticulationNetworkCounts

noncomputable section

variable {V : Type*} [Fintype V] (G : Digraph V)

open Classical in
/-- A rooted phylogenetic network is a finite simple DAG reachable from a root $r$ in which
only vertices with multiple parents may have a single child. The sinks are the taxa, with
their vertex names as labels. The one-vertex network is allowed. -/
def IsPhyloDAG (r : V) : Prop :=
  G.IsAcyclic ∧ (∀ v, Relation.ReflTransGen G.Adj r v) ∧
    ∀ v, (G.childrenOf v).card = 1 → 1 < inDegree G v

open Classical in
/-- A non-trivial block of a finite digraph is a maximal vertex set whose induced undirected
graph has at least three vertices and stays connected after deleting zero or one vertex. -/
def IsNontrivialBlock (B : Finset V) : Prop :=
  Maximal (fun S : Finset V ↦ (G.toSimpleGraphInclusive.induce (S : Set V)).IsVertexConnected 2) B

open Classical in
/-- The root of a block belongs to the block and reaches every vertex of it. -/
def IsBlockRoot (B : Finset V) (r : V) : Prop :=
  r ∈ B ∧ B ⊆ G.extendedDescendants r

open Classical in
/-- A network has level at most one if each non-trivial block contains at most one hybrid
vertex other than the root of the block. A hybrid vertex has more than one parent. -/
def IsLevelOne : Prop :=
  ∀ B, IsNontrivialBlock G B →
    (B.filter fun v ↦ ¬ IsBlockRoot G B v ∧ 1 < inDegree G v).card ≤ 1

open Classical in
/-- The retained children of $v$ are its out-neighbours outside every non-trivial block
containing $v$ but not rooted at $v$. A vertex is relevant if it retains at least two children. -/
def relevantChildren (v : V) : Finset V :=
  (G.childrenOf v).filter fun u ↦
    ¬ ∃ B, IsNontrivialBlock G B ∧ v ∈ B ∧ ¬ IsBlockRoot G B v ∧ u ∈ B

open Classical in
/-- For a block $B$ rooted at $r$, its weight is the sum, over $v$ in $B$ other than $r$,
of the numbers of pairs among the $\kappa_v$ descendants of $v$ in $B$, including $v$ itself. -/
def blockWeight (B : Finset V) (r : V) : ℕ :=
  ∑ v ∈ B.erase r, (B ∩ G.extendedDescendants v).card.choose 2

open Classical in
/-- For $0 \leq \epsilon \leq 2$, a vertex rooting no non-trivial block has weight one.
Otherwise its weight is $\epsilon$ plus the sum of the weights of those blocks. -/
def vertexWeight (ε : Set.Icc (0 : ℝ) 2) (v : V) : ℝ :=
  let blocks := univ.filter fun B ↦ IsNontrivialBlock G B ∧ IsBlockRoot G B v
  if blocks.Nonempty then ε.val + ∑ B ∈ blocks, (blockWeight G B v : ℝ) else 1

open Classical in
/-- The weighted partial cophenetic index $\Phi^*$ of a finite network rooted at $r$, with
$0 \leq \epsilon \leq 2$. Each relevant vertex other than $r$ contributes its weight times
the number of unordered pairs of distinct descendant leaves, counting each leaf only once.

Source: ATLAS, *Weighted total cophenetic index of a phylogenetic network*, Definition;
credit there to Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2, Definition B.5
(not read; unverified). -/
def weightedPartialCophenetic (r : V) (ε : Set.Icc (0 : ℝ) 2) : ℝ :=
  ∑ v ∈ (univ.erase r).filter (fun v ↦ 1 < (relevantChildren G v).card),
    vertexWeight G ε v * ((G.leaves ∩ G.extendedDescendants v).card.choose 2 : ℝ)

open Classical in
/-- The weighted total cophenetic index $\Phi^{**}$ of a finite network rooted at $r$ on $n$
leaves, for $0 \leq \epsilon \leq 2$, is its weighted partial index plus the weight of $r$
times $\binom{n}{2}$. This root term does not require relevance.

Source: ATLAS, *Weighted total cophenetic index of a phylogenetic network*, Definition;
credit there to Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2, Definition B.5
(not read; unverified). -/
def weightedTotalCophenetic (r : V) (ε : Set.Icc (0 : ℝ) 2) : ℝ :=
  weightedPartialCophenetic G r ε + vertexWeight G ε r * (G.leaves.card.choose 2 : ℝ)

open Classical in
/-- The classical total cophenetic index of a rooted tree sums the depth of the lowest common
ancestor over unordered pairs of distinct leaves. Depth here counts the common ancestors of
the pair other than the root, including the lowest one if it is not the root. -/
def classicalCophenetic (r : V) : ℕ :=
  ∑ p ∈ G.leaves.powersetCard 2, ((univ.erase r).filter fun v ↦ p ⊆ G.extendedDescendants v).card

variable {G} {r : V}

open Classical in
private theorem descendantPairSum_le (hG : G.IsAcyclic) (B : Finset V) :
    ∑ v ∈ B, (B ∩ G.extendedDescendants v).card.choose 2 ≤ (B.card + 1).choose 3 := by
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  have mono {v w : V} (h : Relation.ReflTransGen G.Adj v w) : σ v ≤ σ w := by
    induction h with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (hσ e).le
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨x, hx, hmin⟩ := B.exists_min_image σ hB
    -- Removing the first vertex leaves every remaining descendant count unchanged.
    have he (v : V) (hv : v ∈ B.erase x) :
        B ∩ G.extendedDescendants v = B.erase x ∩ G.extendedDescendants v := by
      obtain ⟨hne, hvB⟩ := mem_erase.mp hv
      have hn : x ∉ G.extendedDescendants v := by
        intro h
        have hle := mono (Digraph.mem_extendedDescendants.mp h)
        exact hne (σ.injective (hle.antisymm (hmin v hvB)))
      ext u
      simp only [mem_inter, mem_erase]
      exact ⟨fun h ↦ ⟨⟨fun e ↦ hn (e ▸ h.2), h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
    rw [← add_sum_erase B _ hx, Nat.choose_succ_succ' B.card 2]
    refine Nat.add_le_add (Nat.choose_le_choose 2 (card_le_card inter_subset_left)) ?_
    have hrec := ih (B.erase x) (erase_ssubset hx)
    rw [card_erase_add_one hx] at hrec
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hrec
    intro v hv
    rw [he v hv]

/-- The weight of an $m$-vertex block with a root and a lowest vertex is between $m-2$ and
$\binom{m}{3}$. The bounds hold for any subset of a finite DAG in which one member reaches
every member and one is reached from every member, using the ambient reachability relation.
Subtraction in the lower bound is truncated at zero.

Source: ATLAS, *Weighted total cophenetic index of a phylogenetic network*, Property 1;
level-1 bounds credited there to Knüver, Fischer, Hellmuth and Wicke, arXiv:2307.08654v2,
Proposition D.3 (not read; unverified). The subset version is derived here. -/
theorem blockWeight_bounds (hG : G.IsAcyclic) {B : Finset V} {b z : V} (hb : IsBlockRoot G B b)
    (hz : z ∈ B ∧ ∀ x ∈ B, Relation.ReflTransGen G.Adj x z) :
    B.card - 2 ≤ blockWeight G B b ∧ blockWeight G B b ≤ B.card.choose 3 := by
  classical
  constructor
  · calc
      B.card - 2 ≤ ((B.erase b).erase z).card := by
        rw [card_erase_eq_ite, card_erase_of_mem hb.1]
        split <;> omega
      _ = ∑ _v ∈ (B.erase b).erase z, 1 := by simp
      _ ≤ ∑ v ∈ (B.erase b).erase z, (B ∩ G.extendedDescendants v).card.choose 2 := by
        refine sum_le_sum fun v hv ↦ Nat.choose_pos ?_
        obtain ⟨hne, hv⟩ := mem_erase.mp hv
        have hvB := (mem_erase.mp hv).2
        exact one_lt_card_iff.mpr ⟨v, z, mem_inter.mpr ⟨hvB,
          Digraph.mem_extendedDescendants.mpr .refl⟩, mem_inter.mpr ⟨hz.1,
            Digraph.mem_extendedDescendants.mpr (hz.2 v hvB)⟩, hne⟩
      _ ≤ blockWeight G B b := sum_le_sum_of_subset (erase_subset _ _)
  · have h := descendantPairSum_le hG B
    rw [← add_sum_erase B _ hb.1, inter_eq_left.mpr hb.2, Nat.choose_succ_succ' B.card 2] at h
    exact Nat.le_of_add_le_add_left h

private theorem exists_hybrid_below (hG : G.IsAcyclic) {B : Finset V}
    (hB : IsNontrivialBlock G B) {a : V} (ha : a ∈ B) :
    ∃ v ∈ B, ¬ IsBlockRoot G B v ∧ 1 < inDegree G v ∧ Relation.ReflTransGen G.Adj a v := by
  classical
  let H := G.toSimpleGraphInclusive.induce (B : Set V)
  have hc : H.IsVertexConnected 2 := hB.1
  obtain ⟨σ, hσ⟩ := hG.exists_isTopologicalOrder
  let D := B ∩ G.extendedDescendants a
  have haD : a ∈ D := mem_inter.mpr ⟨ha, Digraph.mem_extendedDescendants.mpr .refl⟩
  obtain ⟨v, hv, hmax⟩ := D.exists_max_image σ ⟨a, haD⟩
  obtain ⟨hvB, hvD⟩ := mem_inter.mp hv
  have hav := Digraph.mem_extendedDescendants.mp hvD
  let x : (B : Set V) := ⟨v, hvB⟩
  -- The last reachable vertex in topological order has only parents as block neighbours.
  have parent (u : (B : Set V)) (hu : u ∈ H.neighborFinset x) : G.Adj u v := by
    have h : G.Adj v u ∨ G.Adj u v := (H.mem_neighborFinset x u |>.mp hu).2
    refine h.resolve_left fun e ↦ (hmax u ?_).not_gt (hσ e)
    exact mem_inter.mpr ⟨u.property, Digraph.mem_extendedDescendants.mpr (hav.tail e)⟩
  have hlarge : 1 < (H.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hc.two_le_degree x
  obtain ⟨u, w, hu, hw, hne⟩ := one_lt_card_iff.mp hlarge
  refine ⟨v, hvB, fun hb ↦ hG v (Relation.TransGen.tail'
    (Digraph.mem_extendedDescendants.mp (hb.2 u.property)) (parent u hu)), ?_, hav⟩
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]
  refine ⟨⟨⟨u, parent u hu⟩, ⟨w, parent w hw⟩, fun e ↦ hne (Subtype.ext ?_)⟩⟩
  exact congrArg (fun p : {y // G.Adj y v} ↦ p.val) e

/-- Every non-trivial block of a level-1 phylogenetic network has a unique lowest vertex,
a member of the block reachable from all its vertices. This holds for any finite DAG with
at most one hybrid other than the block root in each non-trivial block. -/
theorem lowest_existsUnique (hG : G.IsAcyclic) (h₁ : IsLevelOne G) {B : Finset V}
    (hB : IsNontrivialBlock G B) : ∃! z, z ∈ B ∧ ∀ x ∈ B, Relation.ReflTransGen G.Adj x z := by
  classical
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (lt_trans (by decide : 0 < 2) hB.1.card_gt)
  obtain ⟨z, hz, hn, hd, -⟩ := exists_hybrid_below hG hB a.property
  have reach (x : V) (hx : x ∈ B) : Relation.ReflTransGen G.Adj x z := by
    obtain ⟨w, hw, hn', hd', hxw⟩ := exists_hybrid_below hG hB hx
    have he := card_le_one.mp (h₁ B hB) w (mem_filter.mpr ⟨hw, hn', hd'⟩) z
      (mem_filter.mpr ⟨hz, hn, hd⟩)
    exact he ▸ hxw
  refine ⟨z, ⟨hz, reach⟩, fun w hw ↦ ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hw.2 z hz) with e | p
  · exact e
  · exact (hG z (p.trans_left (reach w hw.1))).elim

omit [Fintype V] in
private theorem no_blocks_of_tree [Finite V] (ht : G.IsRootedTree r) (B : Finset V) :
    ¬ IsNontrivialBlock G B := by
  classical
  let _ := Fintype.ofFinite V
  intro hB
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (lt_trans (by decide : 0 < 2) hB.1.card_gt)
  obtain ⟨v, -, -, hd, -⟩ := exists_hybrid_below ht.1 hB a.property
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial] at hd
  obtain ⟨⟨u, w, hne⟩⟩ := hd
  have hvr : v ≠ r := fun e ↦ ht.2.1 u (e ▸ u.property)
  exact hne (Subtype.ext ((ht.2.2.1 v hvr).unique u.property w.property))

private theorem vertexWeight_of_tree (ht : G.IsRootedTree r) (ε : Set.Icc (0 : ℝ) 2) (v : V) :
    vertexWeight G ε v = 1 := by
  classical
  simp [vertexWeight, no_blocks_of_tree ht]

open Classical in
private theorem pairs_at_vertex (G : Digraph V) (v : V) :
    ((G.leaves.powersetCard 2).filter fun p ↦ p ⊆ G.extendedDescendants v).card =
      (G.leaves ∩ G.extendedDescendants v).card.choose 2 := by
  rw [← card_powersetCard]
  congr 1
  ext p
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

open Classical in
/-- For a finite rooted tree with no unary vertices and $n$ leaves, the weighted total index
minus $\binom{n}{2}$ equals the classical total cophenetic index, for every $\epsilon$ in
$[0,2]$. This includes the tree consisting only of the root. -/
theorem weightedTotal_of_tree (ht : G.IsRootedTree r) (hbranch : ∀ v, (G.childrenOf v).card ≠ 1)
    (ε : Set.Icc (0 : ℝ) 2) :
    weightedTotalCophenetic G r ε - (G.leaves.card.choose 2 : ℝ) = classicalCophenetic G r := by
  rw [weightedTotalCophenetic, vertexWeight_of_tree ht, one_mul, add_sub_cancel_right]
  -- Count incidences of non-root vertices and pairs of leaves below them in either order.
  have hcount : classicalCophenetic G r =
      ∑ v ∈ univ.erase r, (G.leaves ∩ G.extendedDescendants v).card.choose 2 := by
    unfold classicalCophenetic
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ ↦ (card_filter _ _).symm.trans (pairs_at_vertex G v)
  rw [hcount, Nat.cast_sum, weightedPartialCophenetic, sum_filter]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [vertexWeight_of_tree ht, one_mul]
  have hc : relevantChildren G v = G.childrenOf v := by
    simp [relevantChildren, no_blocks_of_tree ht]
  rw [hc]
  split
  · rfl
  · have hz : (G.childrenOf v).card = 0 := by have := hbranch v; omega
    have hs : G.leaves ∩ G.extendedDescendants v ⊆ {v} := by
      intro u hu
      have h := Digraph.mem_extendedDescendants.mp (mem_inter.mp hu).2
      rcases Relation.ReflTransGen.cases_head h with e | ⟨w, hw, -⟩
      · exact mem_singleton.mpr e.symm
      · exact False.elim ((card_pos.mpr ⟨w, Digraph.mem_childrenOf.mpr hw⟩).ne' hz)
    have hle := card_le_card hs
    rw [card_singleton] at hle
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end

end Domains.Biology.Phylogenetics.WeightedCophenetic

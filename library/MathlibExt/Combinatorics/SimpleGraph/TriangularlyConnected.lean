/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.GCongr

/-!
# Triangle-paths and triangularly connected subgraphs

A triangle of a simple graph is a set of three pairwise adjacent vertices, encoded as a
`3`-clique, and its edges are the unordered pairs of distinct vertices of the triangle
(`SimpleGraph.IsEdgeOn`). A triangle-path is a sequence of triangles in which consecutive
triangles share exactly one edge and non-consecutive triangles share no edge. A subgraph `C` of
a simple graph is triangularly connected when it is connected and any two distinct edges of `C`
lie on the first and the last triangle of a triangle-path made of triangles of `C`.
Kristensen et al. build clusters of orthologous groups from these subgraphs.

## Main results

- `SimpleGraph.sharesOneEdge_iff` and `SimpleGraph.sharesNoEdge_iff`: two finite vertex sets
  share a single edge if and only if their intersection has two elements, and share no edge if
  and only if their intersection has at most one element.
- `SimpleGraph.Subgraph.isTriangularlyConnected_induce_of_isNClique`: for a triangle `t` of a
  simple graph `G`, the subgraph of `G` induced on `t` is triangularly connected.
- `SimpleGraph.Subgraph.IsTriangularlyConnected.sup`: if two triangularly connected subgraphs
  of a simple graph have a common edge, then their union is triangularly connected.
- `SimpleGraph.Subgraph.disjoint_edgeSet_of_maximal_isTriangularlyConnected` and
  `SimpleGraph.Subgraph.not_isNClique_of_maximal_isTriangularlyConnected`: two distinct
  subgraphs that are each maximal among the triangularly connected subgraphs of a simple graph
  have no common edge and no common triangle.
- `SimpleGraph.Subgraph.exists_maximal_isTriangularlyConnected_ge`: on a finite vertex type,
  every triangularly connected subgraph is contained in a maximal triangularly connected
  subgraph.
- `SimpleGraph.card_cliqueFinset_le_of_coloring` and
  `SimpleGraph.card_edgeFinset_le_of_coloring`: for a finite simple graph with a proper
  coloring by a finite type of colors `ι` in which each color class has at most `p` vertices,
  there are at most `(Fintype.card ι).choose k * p ^ k` cliques with `k` vertices and at most
  `(Fintype.card ι).choose 2 * p ^ 2` edges.

## Source

D. M. Kristensen, L. Kannan, M. K. Coleman, Y. I. Wolf, A. Sorokin, E. V. Koonin and
A. Mushegian, *A low-polynomial algorithm for assembling clusters of orthologous groups from
intergenomic symmetric best matches*, Bioinformatics 26 (2010), 1481–1487,
doi:10.1093/bioinformatics/btq229, Section 2.1 "Theory". The article credits the term
triangularly connected to G. Fan, *Nowhere-zero 3-flows in triangularly connected graphs*,
J. Combin. Theory Ser. B 98 (2008), 1325–1336.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- **Edge on a vertex set.** For a finite vertex set `t` and an unordered pair `e : Sym2 V`,
`IsEdgeOn t e` holds when `e` is not a loop and both endpoints of `e` belong to `t`. The edges
of a triangle `t` are the pairs `e` with `IsEdgeOn t e`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (edges of triangles in the definition of a triangle-path). -/
def IsEdgeOn (t : Finset V) (e : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ t

/-- **Triangles sharing a single edge.** For finite vertex sets `t` and `t'`,
`SharesOneEdge t t'` holds when exactly one unordered pair `e : Sym2 V` satisfies both
`IsEdgeOn t e` and `IsEdgeOn t' e`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a triangle-path: consecutive triangles "share a single edge"). -/
def SharesOneEdge (t t' : Finset V) : Prop :=
  ∃! e : Sym2 V, IsEdgeOn t e ∧ IsEdgeOn t' e

/-- **Triangles sharing no edge.** For finite vertex sets `t` and `t'`, `SharesNoEdge t t'`
holds when no unordered pair `e : Sym2 V` satisfies both `IsEdgeOn t e` and `IsEdgeOn t' e`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a triangle-path: other pairs of triangles "do not share any
edges"). -/
def SharesNoEdge (t t' : Finset V) : Prop :=
  ∀ e : Sym2 V, IsEdgeOn t e → ¬ IsEdgeOn t' e

/-- **Triangle-path.** For a simple graph `H`, a natural number `k` and a sequence
`T : Fin (k + 1) → Finset V` of `k + 1` finite vertex sets, `H.IsTrianglePath T` holds when

* each `T i` is a triangle of `H`, that is, `H.IsNClique 3 (T i)`;
* `SharesOneEdge (T i) (T j)` whenever `j = i + 1`;
* `SharesNoEdge (T i) (T j)` whenever `i + 1 < j`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a triangle-path, there indexed `T₁, …, Tₖ`). -/
structure IsTrianglePath (H : SimpleGraph V) {k : ℕ} (T : Fin (k + 1) → Finset V) :
    Prop where
  isNClique (i : Fin (k + 1)) : H.IsNClique 3 (T i)
  sharesOneEdge (i j : Fin (k + 1)) : (j : ℕ) = i + 1 → SharesOneEdge (T i) (T j)
  sharesNoEdge (i j : Fin (k + 1)) : (i : ℕ) + 1 < j → SharesNoEdge (T i) (T j)

namespace Subgraph

variable {G : SimpleGraph V}

/-- **Triangularly connected subgraph.** A subgraph `C` of a simple graph `G` is triangularly
connected when `C` is connected and, for any two distinct edges `e` and `e'` of `C`, there are
a natural number `k` and a triangle-path `T : Fin (k + 1) → Finset V` in `C.spanningCoe` (the
graph on `V` whose edges are the edges of `C`) with `IsEdgeOn (T 0) e` and
`IsEdgeOn (T (Fin.last k)) e'`. As in Mathlib, a connected subgraph has at least one vertex.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a triangularly connected subgraph). -/
def IsTriangularlyConnected (C : G.Subgraph) : Prop :=
  C.Connected ∧ ∀ e ∈ C.edgeSet, ∀ e' ∈ C.edgeSet, e ≠ e' →
    ∃ (k : ℕ) (T : Fin (k + 1) → Finset V), C.spanningCoe.IsTrianglePath T ∧
      IsEdgeOn (T 0) e ∧ IsEdgeOn (T (Fin.last k)) e'

end Subgraph

/-- **Edges on a vertex set are pairs of distinct members.** For a finite vertex set `t` and
vertices `a` and `b`, the pair `s(a, b)` is an edge on `t` exactly when `a ≠ b`, `a ∈ t` and
`b ∈ t`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (a triangle is a set of three pairwise adjacent vertices). -/
theorem isEdgeOn_mk {t : Finset V} {a b : V} : IsEdgeOn t s(a, b) ↔ a ≠ b ∧ a ∈ t ∧ b ∈ t := by
  simp [IsEdgeOn, Sym2.mem_iff, or_imp, forall_and]

private theorem isEdgeOn_inter [DecidableEq V] {t t' : Finset V} {e : Sym2 V} :
    IsEdgeOn (t ∩ t') e ↔ IsEdgeOn t e ∧ IsEdgeOn t' e := by
  induction e using Sym2.ind with
  | mk a b =>
    simp only [isEdgeOn_mk, Finset.mem_inter]
    tauto

private theorem forall_not_isEdgeOn_iff {s : Finset V} :
    (∀ e, ¬ IsEdgeOn s e) ↔ s.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro h a ha b hb
    by_contra hab
    exact h s(a, b) (isEdgeOn_mk.2 ⟨hab, ha, hb⟩)
  · intro h e he
    induction e using Sym2.ind with
    | mk a b =>
      obtain ⟨hab, ha, hb⟩ := isEdgeOn_mk.1 he
      exact hab (h a ha b hb)

private theorem existsUnique_isEdgeOn_iff {s : Finset V} :
    (∃! e, IsEdgeOn s e) ↔ s.card = 2 := by
  classical
  rw [Finset.card_eq_two]
  constructor
  · rintro ⟨e, he, huniq⟩
    induction e using Sym2.ind with
    | mk a b =>
      obtain ⟨hab, ha, hb⟩ := isEdgeOn_mk.1 he
      refine ⟨a, b, hab, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx => ?_, ?_⟩
      · rcases eq_or_ne x a with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Sym2.congr_right.1 (huniq s(a, x) (isEdgeOn_mk.2 ⟨Ne.symm h1, ha, hx⟩)))
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨s(a, b), isEdgeOn_mk.2 ⟨hab, by simp, by simp⟩, fun e he => ?_⟩
    induction e using Sym2.ind with
    | mk x y =>
      obtain ⟨hxy, hx, hy⟩ := isEdgeOn_mk.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy

/-- **Sharing a single edge means sharing exactly two vertices.** For finite vertex sets `t`
and `t'`, `SharesOneEdge t t'` holds exactly when the intersection `t ∩ t'` has two
elements.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a triangle-path: consecutive triangles "share a single edge"). -/
theorem sharesOneEdge_iff [DecidableEq V] {t t' : Finset V} :
    SharesOneEdge t t' ↔ (t ∩ t').card = 2 := by
  rw [← existsUnique_isEdgeOn_iff]
  unfold SharesOneEdge
  simp only [isEdgeOn_inter]

/-- **Sharing no edge means sharing at most one vertex.** For finite vertex sets `t` and `t'`,
`SharesNoEdge t t'` holds exactly when the intersection `t ∩ t'` has at most one element.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definition of a triangle-path: other pairs of triangles "do not share any
edges"). -/
theorem sharesNoEdge_iff [DecidableEq V] {t t' : Finset V} :
    SharesNoEdge t t' ↔ (t ∩ t').card ≤ 1 := by
  rw [← forall_not_isEdgeOn_iff]
  unfold SharesNoEdge
  simp only [isEdgeOn_inter, not_and]

private theorem card_inter_le_two_of_ne [DecidableEq V] {t t' : Finset V} (ht : t.card = 3)
    (ht' : t'.card = 3) (hne : t ≠ t') : (t ∩ t').card ≤ 2 := by
  by_contra h
  have h3 : (t ∩ t').card = 3 := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := t) (s₂ := t'))
    omega
  have e1 : t ∩ t' = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have e2 : t ∩ t' = t' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (e1.symm.trans e2)

private theorem sharesOneEdge_of_ne {t t' : Finset V} (ht : t.card = 3)
    (ht' : t'.card = 3) (hne : t ≠ t') (he : ∃ e, IsEdgeOn t e ∧ IsEdgeOn t' e) :
    SharesOneEdge t t' := by
  classical
  rw [sharesOneEdge_iff]
  refine le_antisymm (card_inter_le_two_of_ne ht ht' hne) ?_
  by_contra h
  obtain ⟨e, he⟩ := he
  exact forall_not_isEdgeOn_iff.2 (by omega) e (isEdgeOn_inter.2 he)

/-- A sequence of triangles of `H` indexed by `0, …, k` in which consecutive members share an
edge. -/
private def IsTriangleWalk (H : SimpleGraph V) (T : ℕ → Finset V) (k : ℕ) : Prop :=
  (∀ i ≤ k, H.IsNClique 3 (T i)) ∧ ∀ i < k, ∃ e, IsEdgeOn (T i) e ∧ IsEdgeOn (T (i + 1)) e

private theorem walk_splice {H : SimpleGraph V} {T : ℕ → Finset V} {k i d : ℕ}
    (hT : IsTriangleWalk H T k) (hik : i + d ≤ k)
    (hshare : i + d < k → ∃ e, IsEdgeOn (T i) e ∧ IsEdgeOn (T (i + d + 1)) e) :
    IsTriangleWalk H (fun n => if n ≤ i then T n else T (n + d)) (k - d) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hT.1 n (by omega)
    · exact hT.1 (n + d) (by omega)
  · dsimp only
    split_ifs with h h'
    · exact hT.2 n (by omega)
    · obtain rfl : n = i := by omega
      rw [show n + 1 + d = n + d + 1 by omega]
      exact hshare (by omega)
    · omega
    · rw [show n + 1 + d = n + d + 1 by omega]
      exact hT.2 (n + d) (by omega)

private theorem exists_trianglePath_of_walk {H : SimpleGraph V} :
    ∀ (k : ℕ) (T : ℕ → Finset V), IsTriangleWalk H T k →
      ∃ (m : ℕ) (P : Fin (m + 1) → Finset V), H.IsTrianglePath P ∧ P 0 = T 0 ∧
        P (Fin.last m) = T k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT
    by_cases h1 : ∃ i < k, T i = T (i + 1)
    · obtain ⟨i, hik, hi⟩ := h1
      have hw : IsTriangleWalk H (fun n => if n ≤ i then T n else T (n + 1)) (k - 1) :=
        walk_splice hT (by omega) fun h => by
          obtain ⟨e, he1, he2⟩ := hT.2 (i + 1) h
          exact ⟨e, by rw [hi]; exact he1, he2⟩
      obtain ⟨m, P, hP, h0, hl⟩ := ih (k - 1) (by omega) _ hw
      refine ⟨m, P, hP, by simpa using h0, ?_⟩
      rw [hl]
      split_ifs with h
      · rw [show k - 1 = i by omega, hi, show i + 1 = k by omega]
      · rw [show k - 1 + 1 = k by omega]
    by_cases h2 : ∃ i j, i + 1 < j ∧ j ≤ k ∧ ∃ e, IsEdgeOn (T i) e ∧ IsEdgeOn (T j) e
    · obtain ⟨i, j, hij, hjk, hshare⟩ := h2
      have hw : IsTriangleWalk H (fun n => if n ≤ i then T n else T (n + (j - i - 1)))
          (k - (j - i - 1)) :=
        walk_splice hT (by omega) fun _ => by
          rw [show i + (j - i - 1) + 1 = j by omega]
          exact hshare
      obtain ⟨m, P, hP, h0, hl⟩ := ih (k - (j - i - 1)) (by omega) _ hw
      refine ⟨m, P, hP, by simpa using h0, ?_⟩
      rw [hl]
      split_ifs with h
      · omega
      · rw [show k - (j - i - 1) + (j - i - 1) = k by omega]
    refine ⟨k, fun i => T i, ⟨fun i => hT.1 i (Nat.lt_succ_iff.mp i.isLt), fun i j hij => ?_,
      fun i j hij e he he' => h2 ⟨i, j, hij, Nat.lt_succ_iff.mp j.isLt, e, he, he'⟩⟩,
      by simp, by simp⟩
    have hj := j.isLt
    have hik : (i : ℕ) < k := by omega
    rw [hij]
    exact sharesOneEdge_of_ne (hT.1 i hik.le).card_eq (hT.1 (i + 1) hik).card_eq
      (fun h => h1 ⟨i, hik, h⟩) (hT.2 i hik)

private theorem isTrianglePath_mono {H H' : SimpleGraph V} (hle : H ≤ H') {k : ℕ}
    {P : Fin (k + 1) → Finset V} (hP : H.IsTrianglePath P) : H'.IsTrianglePath P :=
  ⟨fun i => (hP.isNClique i).mono hle, hP.sharesOneEdge, hP.sharesNoEdge⟩

private theorem isTriangleWalk_of_isTrianglePath {H : SimpleGraph V} {k : ℕ}
    {P : Fin (k + 1) → Finset V} (hP : H.IsTrianglePath P) :
    IsTriangleWalk H (fun n => if h : n ≤ k then P ⟨n, Nat.lt_succ_of_le h⟩ else ∅) k := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [hi, ↓reduceDIte]
    exact hP.isNClique _
  · simp only [hi.le, show i + 1 ≤ k from hi, ↓reduceDIte]
    obtain ⟨e, he, -⟩ := hP.sharesOneEdge ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
    exact ⟨e, he⟩

/-- Two unordered pairs joined by a walk of triangles of `H`. -/
private def Linked (H : SimpleGraph V) (e e' : Sym2 V) : Prop :=
  ∃ (k : ℕ) (T : ℕ → Finset V), IsTriangleWalk H T k ∧ IsEdgeOn (T 0) e ∧ IsEdgeOn (T k) e'

private theorem linked_trans {H : SimpleGraph V} {e f e' : Sym2 V} (h₁ : Linked H e f)
    (h₂ : Linked H f e') : Linked H e e' := by
  obtain ⟨k₁, T₁, hT₁, he, hf⟩ := h₁
  obtain ⟨k₂, T₂, hT₂, hf', he'⟩ := h₂
  refine ⟨k₁ + 1 + k₂, fun n => if n ≤ k₁ then T₁ n else T₂ (n - (k₁ + 1)),
    ⟨fun n hn => ?_, fun n hn => ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hT₁.1 n h
    · exact hT₂.1 _ (by omega)
  · dsimp only
    split_ifs with h h'
    · exact hT₁.2 n (by omega)
    · obtain rfl : n = k₁ := by omega
      rw [show n + 1 - (n + 1) = 0 by omega]
      exact ⟨f, hf, hf'⟩
    · omega
    · rw [show n + 1 - (k₁ + 1) = n - (k₁ + 1) + 1 by omega]
      exact hT₂.2 _ (by omega)
  · simpa using he
  · dsimp only
    split_ifs with h
    · omega
    · rwa [show k₁ + 1 + k₂ - (k₁ + 1) = k₂ by omega]

private theorem linked_of_isTriangularlyConnected {G : SimpleGraph V} {C : G.Subgraph}
    (hC : C.IsTriangularlyConnected) {H : SimpleGraph V} (hle : C.spanningCoe ≤ H)
    {e e' : Sym2 V} (he : e ∈ C.edgeSet) (he' : e' ∈ C.edgeSet) : e = e' ∨ Linked H e e' := by
  by_cases h : e = e'
  · exact Or.inl h
  · obtain ⟨k, P, hP, h0, hk⟩ := hC.2 e he e' he' h
    refine Or.inr ⟨k, _, isTriangleWalk_of_isTrianglePath (isTrianglePath_mono hle hP), ?_, ?_⟩
    · simp only [Nat.zero_le, ↓reduceDIte]
      exact h0
    · simp only [le_refl, ↓reduceDIte]
      exact hk

namespace Subgraph

variable {G : SimpleGraph V}

/-- **Union of triangularly connected subgraphs with a common edge.** Let `C₁` and `C₂` be
triangularly connected subgraphs of a simple graph `G`, and let `f` be an edge of both `C₁`
and `C₂`. Then the union `C₁ ⊔ C₂` is triangularly connected.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the remark after the definition of a COG that these subgraphs are
edge-disjoint). -/
theorem IsTriangularlyConnected.sup {C₁ C₂ : G.Subgraph} (h₁ : C₁.IsTriangularlyConnected)
    (h₂ : C₂.IsTriangularlyConnected) {f : Sym2 V} (hf₁ : f ∈ C₁.edgeSet)
    (hf₂ : f ∈ C₂.edgeSet) : (C₁ ⊔ C₂).IsTriangularlyConnected := by
  classical
  refine ⟨?_, fun e he e' he' hne => ?_⟩
  · induction f using Sym2.ind with
    | mk a b =>
      exact connected_sup h₁.1.preconnected h₂.1.preconnected
        ⟨a, C₁.edge_vert (Subgraph.mem_edgeSet.1 hf₁), C₂.edge_vert (Subgraph.mem_edgeSet.1 hf₂)⟩
  · have hle₁ : C₁.spanningCoe ≤ (C₁ ⊔ C₂).spanningCoe := spanningCoe_le_of_le le_sup_left
    have hle₂ : C₂.spanningCoe ≤ (C₁ ⊔ C₂).spanningCoe := spanningCoe_le_of_le le_sup_right
    have L : ∀ x ∈ (C₁ ⊔ C₂).edgeSet,
        (x = f ∨ Linked (C₁ ⊔ C₂).spanningCoe x f) ∧
          (f = x ∨ Linked (C₁ ⊔ C₂).spanningCoe f x) := by
      intro x hx
      rw [Subgraph.edgeSet_sup] at hx
      rcases hx with hx | hx
      · exact ⟨linked_of_isTriangularlyConnected h₁ hle₁ hx hf₁,
          linked_of_isTriangularlyConnected h₁ hle₁ hf₁ hx⟩
      · exact ⟨linked_of_isTriangularlyConnected h₂ hle₂ hx hf₂,
          linked_of_isTriangularlyConnected h₂ hle₂ hf₂ hx⟩
    have hL : Linked (C₁ ⊔ C₂).spanningCoe e e' := by
      rcases (L e he).1 with h | h <;> rcases (L e' he').2 with h' | h'
      · exact absurd (h.trans h') hne
      · exact h ▸ h'
      · exact h' ▸ h
      · exact linked_trans h h'
    obtain ⟨k, T, hT, h0, hk⟩ := hL
    obtain ⟨m, P, hP, hP0, hPm⟩ := exists_trianglePath_of_walk k T hT
    exact ⟨m, P, hP, hP0 ▸ h0, hPm ▸ hk⟩

/-- **A triangle spans a triangularly connected subgraph.** For a simple graph `G` and a
triangle `t` of `G` (`G.IsNClique 3 t`), the subgraph of `G` induced on `t` is triangularly
connected.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (definitions of a triangle and of a triangularly connected subgraph). -/
theorem isTriangularlyConnected_induce_of_isNClique {t : Finset V} (ht : G.IsNClique 3 t) :
    ((⊤ : G.Subgraph).induce (t : Set V)).IsTriangularlyConnected := by
  have hadj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ((⊤ : G.Subgraph).induce (t : Set V)).Adj x y :=
    fun x hx y hy hxy => ⟨hx, hy, ht.isClique hx hy hxy⟩
  have hE : ∀ x ∈ ((⊤ : G.Subgraph).induce (t : Set V)).edgeSet, IsEdgeOn t x := by
    intro x hx
    induction x using Sym2.ind with
    | mk a b =>
      obtain ⟨ha, hb, hab⟩ := Subgraph.mem_edgeSet.1 hx
      exact isEdgeOn_mk.2 ⟨G.ne_of_adj hab, ha, hb⟩
  refine ⟨?_, fun e he e' he' _ => ⟨0, fun _ => t, ⟨fun _ => ?_, fun i j hij => ?_,
    fun i j hij => ?_⟩, hE e he, hE e' he'⟩⟩
  · rw [Subgraph.connected_iff]
    refine ⟨Subgraph.preconnected_iff.2 fun u v => ?_, ?_⟩
    · by_cases huv : u = v
      · subst huv
        exact Reachable.refl _
      · exact Adj.reachable (hadj u u.2 v v.2 fun h => huv (Subtype.ext h))
    · have h3 := ht.card_eq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      exact ⟨x, hx⟩
  · exact ⟨fun x hx y hy hxy => hadj x hx y hy hxy, ht.card_eq⟩
  · have := i.isLt
    have := j.isLt
    omega
  · have := i.isLt
    have := j.isLt
    omega

private theorem eq_of_maximal_isTriangularlyConnected {C₁ C₂ : G.Subgraph}
    (h₁ : Maximal IsTriangularlyConnected C₁) (h₂ : Maximal IsTriangularlyConnected C₂)
    {e : Sym2 V} (he₁ : e ∈ C₁.edgeSet) (he₂ : e ∈ C₂.edgeSet) : C₁ = C₂ := by
  have hU := h₁.1.sup h₂.1 he₁ he₂
  exact le_antisymm (le_sup_left.trans (h₂.2 hU le_sup_right))
    (le_sup_right.trans (h₁.2 hU le_sup_left))

/-- **Distinct maximal triangularly connected subgraphs are edge-disjoint.** Let `C₁` and `C₂`
be subgraphs of a simple graph `G` that are each maximal among the triangularly connected
subgraphs of `G`. If `C₁ ≠ C₂`, then `C₁` and `C₂` have no common edge.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the remark after the definition of a COG that these subgraphs are
edge-disjoint). -/
theorem disjoint_edgeSet_of_maximal_isTriangularlyConnected {C₁ C₂ : G.Subgraph}
    (h₁ : Maximal IsTriangularlyConnected C₁) (h₂ : Maximal IsTriangularlyConnected C₂)
    (hne : C₁ ≠ C₂) : Disjoint C₁.edgeSet C₂.edgeSet :=
  Set.disjoint_left.2 fun _ he₁ he₂ => hne (eq_of_maximal_isTriangularlyConnected h₁ h₂ he₁ he₂)

/-- **Distinct maximal triangularly connected subgraphs are triangle-disjoint.** Let `C₁` and
`C₂` be subgraphs of a simple graph `G` that are each maximal among the triangularly connected
subgraphs of `G`, with `C₁ ≠ C₂`. If `t` is a triangle of `C₁`, that is,
`C₁.spanningCoe.IsNClique 3 t`, then `t` is not a triangle of `C₂`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (proof of the theorem on EdgeSearch, Statement 2: edge-disjoint subgraphs are
triangle-disjoint). -/
theorem not_isNClique_of_maximal_isTriangularlyConnected {C₁ C₂ : G.Subgraph}
    (h₁ : Maximal IsTriangularlyConnected C₁) (h₂ : Maximal IsTriangularlyConnected C₂)
    (hne : C₁ ≠ C₂) {t : Finset V} (ht₁ : C₁.spanningCoe.IsNClique 3 t) :
    ¬ C₂.spanningCoe.IsNClique 3 t := by
  intro ht₂
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < t.card by have := ht₁.card_eq; omega)
  exact Set.disjoint_left.1 (disjoint_edgeSet_of_maximal_isTriangularlyConnected h₁ h₂ hne)
    (Subgraph.mem_edgeSet.2 (ht₁.isClique ha hb hab))
    (Subgraph.mem_edgeSet.2 (ht₂.isClique ha hb hab))

/-- **Maximal triangularly connected subgraphs exist on finite graphs.** For a simple graph `G`
on a finite vertex type `V` and a triangularly connected subgraph `C` of `G`, there is a
subgraph `C'` of `G` with `C ≤ C'` that is maximal among the triangularly connected subgraphs
of `G`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (COGs grow by adding triangles "until no new members can be added"). -/
theorem exists_maximal_isTriangularlyConnected_ge [Finite V] {C : G.Subgraph}
    (hC : C.IsTriangularlyConnected) :
    ∃ C' : G.Subgraph, C ≤ C' ∧ Maximal IsTriangularlyConnected C' := by
  have : Finite G.Subgraph :=
    Finite.of_injective (fun H : G.Subgraph => ((fun v => v ∈ H.verts), H.Adj))
      fun H K h => by
        simp only [Prod.mk.injEq] at h
        exact Subgraph.ext (Set.ext fun v => iff_of_eq (congrFun h.1 v)) h.2
  exact Finite.exists_le_maximal hC

end Subgraph

/-- **Clique count of a graph with small color classes.** Let `G` be a simple graph on a finite
vertex type `V` with a proper coloring `c` by a finite type of colors `ι`, and suppose each
color class `{v | c v = i}` has at most `p` vertices. Then for every `k`, the number of cliques
of `G` with `k` vertices is at most `(Fintype.card ι).choose k * p ^ k`.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the numbers of edges and triangles of the `g`-partite SymBets graph grow as
`O(g ^ 2)` and `O(g ^ 3)`). -/
theorem card_cliqueFinset_le_of_coloring [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : G.Coloring ι) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => c v = i).card ≤ p) (k : ℕ) :
    (G.cliqueFinset k).card ≤ (Fintype.card ι).choose k * p ^ k := by
  classical
  set S := G.cliqueFinset k
  have hinj : ∀ s ∈ S, Set.InjOn c s := fun s hs x hx y hy hxy => by
    by_contra hne
    exact c.valid ((mem_cliqueFinset_iff.1 hs).isClique hx hy hne) hxy
  have himg : S.image (fun s => s.image c) ⊆ (Finset.univ : Finset ι).powersetCard k := by
    intro T hT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hT
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injOn (hinj s hs), (mem_cliqueFinset_iff.1 hs).card_eq]⟩
  have hfib : ∀ T ∈ S.image (fun s => s.image c),
      (S.filter fun s => s.image c = T).card ≤ p ^ k := by
    intro T hT
    have hTk : T.card = k := (Finset.mem_powersetCard.1 (himg hT)).2
    calc (S.filter fun s => s.image c = T).card
        ≤ ((Fintype.piFinset fun i : T => Finset.univ.filter fun v => c v = i).image
            fun f => Finset.univ.image fun i => f i).card := by
          apply Finset.card_le_card
          intro s hs
          rw [Finset.mem_filter] at hs
          obtain ⟨hsS, hsT⟩ := hs
          have hex : ∀ i : T, ∃ x ∈ s, c x = i := fun i => by
            have hi : (i : ι) ∈ s.image c := by
              rw [hsT]
              exact i.2
            rw [Finset.mem_image] at hi
            exact hi
          choose f hfs hfc using hex
          rw [Finset.mem_image]
          refine ⟨f, Fintype.mem_piFinset.2 fun i => by simp [hfc i], ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact hfs i
          · intro hx
            have hcx : c x ∈ T := by
              rw [← hsT]
              exact Finset.mem_image_of_mem c hx
            exact ⟨⟨c x, hcx⟩, hinj s hsS (hfs _) hx (hfc _)⟩
      _ ≤ (Fintype.piFinset fun i : T => Finset.univ.filter fun v => c v = i).card :=
          Finset.card_image_le
      _ = ∏ i : T, (Finset.univ.filter fun v => c v = (i : ι)).card := Fintype.card_piFinset _
      _ ≤ p ^ (Finset.univ : Finset T).card := Finset.prod_le_pow_card _ _ _ fun i _ => hp i
      _ = p ^ k := by rw [Finset.card_univ, Fintype.card_coe, hTk]
  calc S.card ≤ p ^ k * (S.image fun s => s.image c).card := Finset.card_le_mul_card_image S _ hfib
    _ ≤ p ^ k * (Fintype.card ι).choose k := by
        gcongr
        calc _ ≤ ((Finset.univ : Finset ι).powersetCard k).card := Finset.card_le_card himg
          _ = _ := by rw [Finset.card_powersetCard, Finset.card_univ]
    _ = (Fintype.card ι).choose k * p ^ k := Nat.mul_comm _ _

/-- **Edge count of a graph with small color classes.** Let `G` be a simple graph on a finite
vertex type `V` with a proper coloring `c` by a finite type of colors `ι`, and suppose each
color class `{v | c v = i}` has at most `p` vertices. Then `G` has at most
`(Fintype.card ι).choose 2 * p ^ 2` edges.

Source: D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of
orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010),
Section 2.1 (the number of edges of the `g`-partite SymBets graph grows as `O(g ^ 2)`). -/
theorem card_edgeFinset_le_of_coloring [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {ι : Type*} [Fintype ι] [DecidableEq ι] (c : G.Coloring ι) {p : ℕ}
    (hp : ∀ i, (Finset.univ.filter fun v => c v = i).card ≤ p) :
    G.edgeFinset.card ≤ (Fintype.card ι).choose 2 * p ^ 2 := by
  classical
  refine le_trans ?_ (card_cliqueFinset_le_of_coloring c hp 2)
  refine Finset.card_le_card_of_injOn (fun e : Sym2 V => e.toFinset) (fun e he => ?_)
    (fun e _ e' _ h => ?_)
  · induction e using Sym2.ind with
    | mk a b =>
      have hab : G.Adj a b := by simpa using he
      simp only [Finset.mem_coe, mem_cliqueFinset_iff, Sym2.toFinset_mk_eq]
      refine ⟨?_, Finset.card_pair hab.ne⟩
      rw [Finset.coe_pair]
      exact isClique_pair.2 fun _ => hab
  · have h' : e.toFinset = e'.toFinset := h
    exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, h', Sym2.mem_toFinset]

end SimpleGraph

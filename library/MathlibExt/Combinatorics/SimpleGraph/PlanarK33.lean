/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Set.Finite.Lattice

/-!
# A planar graph contains no subdivision of `K₃,₃`

Let nine walks in a planar graph join each of `a₀, a₁, a₂` to each of `b₀, b₁, b₂`. Then, for some
`i ≠ k` and `j ≠ l`, the walk from `aᵢ` to `bⱼ` and the walk from `aₖ` to `bₗ` have a common vertex
(`SimpleGraph.IsPlanar.exists_mem_support_inter`). So a planar graph contains no subdivision of
`K₃,₃` (`SimpleGraph.IsPlanar.not_subdivision_K33`).
-/

open MetaMathlibExt.FiveColor

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Passing above a vertex -/

section Drawing

variable (D : Drawing G)

-- `1` if `u` is not to the right of `v`, and `0` otherwise.
private noncomputable def left (u v : V) : ℤ := tick (D.x u ≤ D.x v)

private lemma left_add_left {u v : V} (h : u ≠ v) : left D u v + left D v u = 1 := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with h | h <;> simp [left, tick, h.le, h.not_ge]

-- The signed number of times that an edge from `a` to `b` passes above the vertex `v`.
private noncomputable def ray (a b v : V) : ℤ := rayEdge D a b (D.x v) (D.y v)

-- The signed number of times that a walk passes above the vertex `v`.
private noncomputable def above (v : V) : ∀ {a b : V}, G.Walk a b → ℤ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => ray D a b v + above v p

-- For two edges without a common end, the change of the first count between the ends of the second
-- edge and the change of the second count between the ends of the first edge differ by a term that
-- depends only on the left-to-right order of the four ends.
private lemma ray_reciprocity {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ray D a b d - ray D a b c + ray D c d a - ray D c d b =
      left D c a - left D d a - left D c b + left D d b := by
  have hne : ({c, d} : Set V) ≠ {a, b} := fun h => by
    have : a ∈ ({c, d} : Set V) := h ▸ Set.mem_insert a _
    simp [hac, had] at this
  have sep (z : ℝ) (h₁ : Span D a b z) (h₂ : Span D c d z) :
      D.height c d z ≠ D.height a b z := fun he => by
    obtain ⟨w, hw, hw', -⟩ := shared_of_equal D hcd hab hne h₂ h₁ he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    grind
  wlog h : D.x c < D.x d generalizing c d
  · have key := this hcd.symm had hac hbd hbc (Set.pair_comm c d ▸ hne)
      (fun z h₁ h₂ => D.height_symm hcd.ne z ▸ sep z h₁ ((span_comm D _ _ _).mp h₂))
      ((not_lt.mp h).lt_of_ne (D.xinj.ne hcd.ne'))
    simp only [ray, rayEdge_rev D hcd.ne] at key ⊢
    omega
  -- The edge `cd` passes below an end `w` of `ab` when it spans `w` and does not pass above it.
  have cut_eq (w : V) (hc : w ≠ c) (hd : w ≠ d) (hw : Span D a b (D.x w))
      (he : D.height a b (D.x w) = D.y w) :
      cut D c d (D.x c) (D.x d) w = left D c w - left D d w - ray D c d w := by
    have hs (h₁ : D.x c < D.x w) (h₂ : D.x w < D.x d) : D.height c d (D.x w) ≠ D.y w :=
      he ▸ sep _ hw ⟨(min_le_left _ _).trans h₁.le, h₂.le.trans (le_max_right _ _)⟩
    simp only [cut, left, ray, rayEdge, tick]
    generalize D.height c d (D.x w) = z at hs
    rcases lt_or_gt_of_ne (D.xinj.ne hc) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (D.xinj.ne hd) with h₂ | h₂
    · simp [h₁.not_gt, h₁.not_ge, h₂.not_ge]
    · exact absurd (h.trans h₂) h₁.not_gt
    · rcases lt_or_gt_of_ne (hs h₁ h₂) with h₃ | h₃ <;>
        simp [h₁, h₁.le, h₂.le, h₂.not_ge, h₃, h₃.not_gt]
    · simp [h₁.le, h₂.le, h₂.not_ge]
  have key := edge_diff D (p := c) (q := d) hab.ne h.le fun z hs ht hz =>
    sep z hz ⟨(min_le_left _ _).trans hs, ht.trans (le_max_right _ _)⟩
  rw [D.height_left, D.height_right hcd.ne,
    cut_eq a hac had ⟨min_le_left _ _, le_max_left _ _⟩ (D.height_left a b),
    cut_eq b hbc hbd ⟨min_le_right _ _, le_max_right _ _⟩ (D.height_right hab.ne)] at key
  simp only [ray] at key ⊢
  omega

private lemma ray_above_reciprocity {a b c d : V} (hab : G.Adj a b) (q : G.Walk c d)
    (ha : a ∉ q.support) (hb : b ∉ q.support) :
    ray D a b d - ray D a b c + above D a q - above D b q =
      left D c a - left D d a - left D c b + left D d b := by
  induction q with
  | nil => simp [above]
  | cons h q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at ha hb
    have := ih ha.2 hb.2
    have := ray_reciprocity D hab h ha.1 (fun e => ha.2 (e ▸ q.start_mem_support)) hb.1
      (fun e => hb.2 (e ▸ q.start_mem_support))
    simp only [above]
    omega

-- The equation of `ray_reciprocity` holds for disjoint walks: add it up over all pairs of edges.
private lemma above_reciprocity {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (h : p.support.Disjoint q.support) :
    above D d p - above D c p + above D a q - above D b q =
      left D c a - left D d a - left D c b + left D d b := by
  induction p with
  | nil => simp [above]
  | cons e p ih =>
    simp only [Walk.support_cons, List.disjoint_cons_left] at h
    have := ih h.2
    have := ray_above_reciprocity D e q h.1 (List.disjoint_left.mp h.2 p.start_mem_support)
    simp only [above]
    omega

end Drawing

/-! ### Nine walks -/

-- In the sum of the 18 equations for the pairs of walks without a common end, every count occurs
-- twice and every comparison with some `a i` an even number of times, but the comparisons of two
-- vertices `b j` and `b l` add up to 9.
private lemma exists_not_disjoint [Finite V] (hG : G.IsPlanar) {a b : Fin 3 → V}
    (p : ∀ i j, G.Walk (a i) (b j)) :
    ∃ i j k l, i ≠ k ∧ j ≠ l ∧ ¬ (p i j).support.Disjoint (p k l).support := by
  by_contra! h
  have : Nonempty V := ⟨a 0⟩
  obtain ⟨D⟩ := drawing_of_planar hG
  have flip (i j : Fin 3) (hij : i ≠ j) : left D (b i) (b j) + left D (b j) (b i) = 1 :=
    left_add_left D fun e => h 0 i 1 j (by decide) hij (p 0 i).end_mem_support
      (by rw [e]; exact (p 1 j).end_mem_support)
  have key (j l : Fin 3) (hjl : j ≠ l) :=
    And.intro (above_reciprocity D (p 0 j) (p 1 l) (h 0 j 1 l (by decide) hjl)) <|
      And.intro (above_reciprocity D (p 0 j) (p 2 l) (h 0 j 2 l (by decide) hjl))
        (above_reciprocity D (p 1 j) (p 2 l) (h 1 j 2 l (by decide) hjl))
  have := key 0 1 (by decide)
  have := key 0 2 (by decide)
  have := key 1 0 (by decide)
  have := key 1 2 (by decide)
  have := key 2 0 (by decide)
  have := key 2 1 (by decide)
  have := flip 0 1 (by decide)
  have := flip 0 2 (by decide)
  have := flip 1 2 (by decide)
  omega

/-- **Nine walks in a planar graph.** Let $G$ be a straight-line planar simple graph
(`SimpleGraph.IsPlanar`), finite or infinite, and, for all $i, j \in \{0, 1, 2\}$, let $p_{ij}$ be a
walk in $G$ from a vertex $a_i$ to a vertex $b_j$. Then there are $i \ne k$ and $j \ne l$ such that
$p_{ij}$ and $p_{kl}$ have a common vertex. The vertices $a_i$ and $b_j$ need not be distinct.

Source: derived here. -/
public theorem IsPlanar.exists_mem_support_inter (hG : G.IsPlanar) {a b : Fin 3 → V}
    (p : ∀ i j, G.Walk (a i) (b j)) :
    ∃ i j k l, i ≠ k ∧ j ≠ l ∧ ∃ v, v ∈ (p i j).support ∧ v ∈ (p k l).support := by
  -- The walks use only finitely many vertices.
  let s : Set V := ⋃ i, ⋃ j, {v | v ∈ (p i j).support}
  have hs (i j v) (hv : v ∈ (p i j).support) : v ∈ s := Set.mem_iUnion₂.mpr ⟨i, j, hv⟩
  have : Finite s :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => List.finite_toSet _).to_subtype
  obtain ⟨i, j, k, l, hik, hjl, h⟩ := exists_not_disjoint
    (planar_of_injective_hom hG (Embedding.induce s).toHom Subtype.val_injective)
    (a := fun i => ⟨a i, hs i 0 _ (p i 0).start_mem_support⟩)
    (b := fun j => ⟨b j, hs 0 j _ (p 0 j).end_mem_support⟩)
    fun i j => (p i j).induce s (hs i j)
  simp only [List.disjoint_left, Walk.support_induce, List.mem_attachWith] at h
  push Not at h
  obtain ⟨v, h₁, h₂⟩ := h
  exact ⟨i, j, k, l, hik, hjl, v, h₁, h₂⟩

/-- **A planar graph contains no subdivision of $K_{3,3}$.** Let $G$ be a straight-line planar
simple graph (`SimpleGraph.IsPlanar`), finite or infinite, let $a_0, a_1, a_2, b_0, b_1, b_2$ be six
distinct vertices of $G$ and, for all $i, j \in \{0, 1, 2\}$, let $p_{ij}$ be a walk in $G$ from
$a_i$ to $b_j$. Then there are $(i, j) \ne (k, l)$ such that $p_{ij}$ and $p_{kl}$ have a common
vertex that is not an end of $p_{ij}$. In particular, $G$ contains no subdivision of $K_{3,3}$: its
nine paths would meet only at common ends.

Source: derived here. -/
public theorem IsPlanar.not_subdivision_K33 (hG : G.IsPlanar) {a b : Fin 3 → V}
    (hab : Function.Injective (Sum.elim a b)) (p : ∀ i j, G.Walk (a i) (b j)) :
    ¬ ∀ i j k l, (i, j) ≠ (k, l) → ∀ v ∈ (p i j).support, v ∈ (p k l).support →
      v = a i ∨ v = b j := fun h => by
  obtain ⟨i, j, k, l, hik, hjl, v, h₁, h₂⟩ := hG.exists_mem_support_inter p
  have hne : (i, j) ≠ (k, l) := fun e => hik (Prod.mk.inj e).1
  have (x y : Fin 3 ⊕ Fin 3) (hx : v = Sum.elim a b x) (hy : v = Sum.elim a b y) : x = y :=
    hab (hx ▸ hy)
  rcases h i j k l hne v h₁ h₂ with e | e <;> rcases h k l i j hne.symm v h₂ h₁ with e' | e'
  · exact hik (Sum.inl.inj (this (.inl i) (.inl k) e e'))
  · exact Sum.inl_ne_inr (this (.inl i) (.inr l) e e')
  · exact Sum.inr_ne_inl (this (.inr j) (.inl k) e e')
  · exact hjl (Sum.inr.inj (this (.inr j) (.inr l) e e'))

end SimpleGraph

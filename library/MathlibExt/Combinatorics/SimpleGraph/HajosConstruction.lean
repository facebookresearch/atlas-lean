/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Order.Preorder.Finite

/-!
# Hajós' construction of highly chromatic graphs

We keep the single-pair identification rule. When a constructible graph maps homomorphically
into another graph, we identify colliding pairs one at a time, stopping at an injective map.
This lets the two witnesses in the maximal-counterexample proof have other vertices in common:
they enter the join as disjoint copies, and only afterwards are coincident images identified.
-/

namespace SimpleGraph

universe u

variable {V W : Type u}

/-- **Graph operation underlying the Hajós join.** In disjoint copies of graphs $G$ and $H$,
choose vertices $a,b$ of $G$ and $c,d$ of $H$. Delete $ab$ and $cd$ if present, identify $a$
with $c$, and join the images of $b$ and $d$ if they are distinct. When $ab$ and $cd$ are edges,
this is the Hajós join.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.2, rule (iii) and Fig. 5.2.2, p. 130,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=8).
-/
@[expose] public noncomputable def hajosJoin (G : SimpleGraph V) (H : SimpleGraph W)
    (a b : V) (c d : W) :
    SimpleGraph (Option ↥({Sum.inl a, Sum.inr c}ᶜ : Set (V ⊕ W))) :=
  (((G \ edge a b) ⊕g (H \ edge c d)) ⊔ edge (.inl b) (.inr d)).contractOutside
    ({Sum.inl a, Sum.inr c}ᶜ : Set (V ⊕ W))

/-- **Constructible graphs for a chromatic threshold.** The $k$-constructible graphs are the
smallest class, up to isomorphism, containing $K_k$ and closed under two operations: identifying
a pair of distinct nonadjacent vertices, and taking a Hajós join of two members.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.2, rules (i)–(iii), p. 130,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=8).
-/
public inductive IsHajosConstructible (k : ℕ) : {V : Type u} → SimpleGraph V → Prop
  | complete {V : Type u} [Finite V] (h : Nat.card V = k) :
      IsHajosConstructible k (⊤ : SimpleGraph V)
  | iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
      (h : IsHajosConstructible k G) (e : G ≃g H) : IsHajosConstructible k H
  | identify {V : Type u} {G : SimpleGraph V} (h : IsHajosConstructible k G) {a b : V}
      (hne : a ≠ b) (hn : ¬ G.Adj a b) : IsHajosConstructible k (G.contractOutside {a, b}ᶜ)
  | join {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsHajosConstructible k G)
      (hH : IsHajosConstructible k H) {a b : V} {c d : W} (hab : G.Adj a b) (hcd : H.Adj c d) :
      IsHajosConstructible k (G.hajosJoin H a b c d)

namespace Hajos

variable {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma collapse_ne_of_adj {a b : V} (hn : ¬ G.Adj a b) {v w} (h : G.Adj v w) :
    collapseOutside {a, b}ᶜ v ≠ collapseOutside {a, b}ᶜ w := by
  classical
  by_cases hv : v ∈ ({a, b}ᶜ : Set V)
  · intro he
    rw [collapseOutside_of_mem _ hv, eq_comm, collapseOutside_eq_some_iff] at he
    exact h.ne he.symm
  by_cases hw : w ∈ ({a, b}ᶜ : Set V)
  · intro he
    rw [collapseOutside_of_mem _ hw, collapseOutside_eq_some_iff] at he
    exact h.ne he
  simp only [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
  grind [adj_symm, G.irrefl]

-- A coloring on the graph with one edge removed extends when the ends have different colors.
private lemma restore {a b : V} {n : ℕ} (f : V → Fin n)
    (hp : ∀ ⦃v w⦄, (G \ edge a b).Adj v w → f v ≠ f w) (hne : f a ≠ f b) : G.Colorable n := by
  refine ⟨Coloring.mk f (fun {v w} hvw => ?_)⟩
  by_cases h : (edge a b).Adj v w
  · rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  · exact hp ⟨hvw, h⟩

private lemma colorable_of_join {a b : V} {c d : W} (hab : G.Adj a b) (hcd : H.Adj c d)
    {n : ℕ} (hc : (G.hajosJoin H a b c d).Colorable n) : G.Colorable n ∨ H.Colorable n := by
  classical
  let F := ((G \ edge a b) ⊕g (H \ edge c d)) ⊔ edge (.inl b) (.inr d)
  let S : Set (V ⊕ W) := {Sum.inl a, Sum.inr c}ᶜ
  have hn : ¬ F.Adj (.inl a) (.inr c) := by
    simp [F, edge_adj, hab.ne, hcd.ne, sum_adj]
  let q := Hom.map (collapseOutside S) F (fun {_ _} h => collapse_ne_of_adj hn h)
  obtain ⟨col⟩ := hc
  let f : F.Coloring (Fin n) := col.comp q
  have he : F.Adj (.inl b) (.inr d) := Or.inr ((edge_adj ..).mpr (by simp))
  have hx : f (.inl a) = f (.inr c) := by
    change col (collapseOutside S (.inl a)) = col (collapseOutside S (.inr c))
    rw [collapseOutside_of_notMem _ (by simp [S]), collapseOutside_of_notMem _ (by simp [S])]
  by_cases h : f (.inl a) = f (.inl b)
  · right
    exact restore (fun w => f (.inr w)) (fun {_ _} hw => f.valid (Or.inl (sum_adj_inr.mpr hw)))
      (by rw [← hx, h]; exact f.valid he)
  · left
    exact restore (fun v => f (.inl v)) (fun {_ _} hv => f.valid (Or.inl (sum_adj_inl.mpr hv))) h

end Hajos

open Hajos in
/-- **Chromatic lower bound from a Hajós construction.** Every $k$-constructible graph has
chromatic number at least $k$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.2, paragraph after Fig. 5.2.2, p. 130,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=8).
-/
public theorem IsHajosConstructible.le_chromaticNumber {k : ℕ} {G : SimpleGraph V}
    (h : G.IsHajosConstructible k) : k ≤ G.chromaticNumber := by
  classical
  induction h with
  | @complete U _ hcard =>
    let := Fintype.ofFinite U
    simp [chromaticNumber_top, ← Nat.card_eq_fintype_card, hcard]
  | iso _ e ih => exact ih.trans (chromaticNumber_mono_of_hom e.toHom)
  | identify _ _ hn ih => exact ih.trans (chromaticNumber_mono_of_hom
      (Hom.map _ _ (fun {_ _} h => collapse_ne_of_adj hn h)))
  | join _ _ hab hcd ih₁ ih₂ =>
    apply le_chromaticNumber_iff_colorable.mpr
    intro n hc
    exact (colorable_of_join hab hcd hc).elim (le_chromaticNumber_iff_colorable.mp ih₁ n)
      (le_chromaticNumber_iff_colorable.mp ih₂ n)

namespace Hajos

variable {k : ℕ} {U : Type u} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}

-- A homomorphism constant on the two vertices descends through their identification.
private noncomputable def descend (f : F →g G) {a b : U} (he : f a = f b) :
    F.contractOutside {a, b}ᶜ →g G := by
  classical
  let S : Set U := {a, b}ᶜ
  let g : Option S → V := Option.elim' (f a) (fun p => f p.val)
  have hg (v : U) : g (collapseOutside S v) = f v := by
    by_cases hv : v ∈ S
    · rw [collapseOutside_of_mem _ hv]; rfl
    · rw [collapseOutside_of_notMem _ hv]
      change f a = f v
      have hp : v = a ∨ v = b := by
        simpa only [S, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
          Set.mem_singleton_iff] using hv
      rcases hp with rfl | rfl
      · rfl
      · exact he
  refine ⟨g, fun {v w} h => ?_⟩
  obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (map_adj' (collapseOutside S) F v w).mp h
  simpa only [hg] using f.map_adj hxy

private abbrev HasHajos (k : ℕ) (G : SimpleGraph V) :=
  ∃ S : G.Subgraph, S.coe.IsHajosConstructible k

-- Factor collisions one pair at a time; the final injective hom gives an actual subgraph.
private theorem image_witness {U : Type u} [Finite U] {F : SimpleGraph U}
    (hF : F.IsHajosConstructible k) (f : F →g G) : HasHajos k G := by
  classical
  generalize hn : Nat.card U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hi : Function.Injective f
    · let c := f.toCopy hi
      exact ⟨c.toSubgraph, hF.iso c.isoToSubgraph⟩
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hi
      have nadj : ¬ F.Adj a b := fun h => (f.map_adj h).ne hab
      let S : Set U := {a, b}ᶜ
      let := Fintype.ofFinite U
      have hlt : Nat.card (Option S) < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_surjective_not_injective (collapseOutside S)
        · exact collapseOutside_surjective ⟨a, by simp [S]⟩
        · exact fun h => hne (h (by simp [S, collapseOutside_of_notMem]))
      exact ih _ hlt (hF.identify hne nadj) (descend f hab) rfl

-- A witness obtained only after adding xy uses that edge. On deleting the edge again,
-- the remaining graph maps to G, with the distinguished vertices mapping to x and y.
private lemma added_edge (hn : ¬ HasHajos k G) {x y : V}
    (hw : HasHajos k (G ⊔ edge x y)) [Finite V] :
    ∃ (S : (G ⊔ edge x y).Subgraph) (a b : S.verts), S.coe.IsHajosConstructible k ∧
      S.coe.Adj a b ∧ a.val = x ∧ b.val = y ∧
      ∀ ⦃v w : S.verts⦄, (S.coe \ edge a b).Adj v w → G.Adj v.val w.val := by
  obtain ⟨S, hS⟩ := hw
  have hxy : S.Adj x y := by
    by_contra h
    apply hn (image_witness hS (G := G) ⟨Subtype.val, ?_⟩)
    intro v w hvw
    rcases S.adj_sub hvw with hv | hv
    · exact hv
    · have ht : S.Adj v.val w.val := hvw
      rcases ((edge_adj ..).mp hv).1 with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact (h (by simpa only [hx, hy] using ht)).elim
      · exact (h (by simpa only [hx, hy] using ht.symm)).elim
  let a : S.verts := ⟨x, S.edge_vert hxy⟩
  let b : S.verts := ⟨y, S.edge_vert hxy.symm⟩
  refine ⟨S, a, b, hS, hxy, rfl, rfl, fun {v w} h => ?_⟩
  rcases S.adj_sub h.1 with h' | h'
  · exact h'
  · exfalso
    apply h.2 ((edge_adj ..).mpr ⟨?_, h.1.ne⟩)
    rcases ((edge_adj ..).mp h').1 with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ⟨Subtype.ext hv, Subtype.ext hw⟩
    · exact Or.inr ⟨Subtype.ext hv, Subtype.ext hw⟩

private noncomputable def joinHom {a b : U} {c d : W} (f : (F \ edge a b) →g G)
    (g : (H \ edge c d) →g G) (heq : f a = g c) (hbd : G.Adj (f b) (g d)) :
    F.hajosJoin H a b c d →g G := by
  let J := ((F \ edge a b) ⊕g (H \ edge c d)) ⊔ edge (.inl b) (.inr d)
  let h : J →g G := ⟨Sum.elim f g, fun {v w} hvw => by
    rcases hvw with h | h
    · rcases v with v | v <;> rcases w with w | w
      · exact f.map_adj (sum_adj_inl.mp h)
      · simp [sum_adj] at h
      · simp [sum_adj] at h
      · exact g.map_adj (sum_adj_inr.mp h)
    · rcases ((edge_adj ..).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbd
      · exact hbd.symm⟩
  exact descend h (a := .inl a) (b := .inr c) heq

private lemma saturated_completeMultipartite [Finite V] (hm : Maximal (fun H => ¬ HasHajos k H) G) :
    G.IsCompleteMultipartite := by
  classical
  by_contra h
  obtain ⟨x, y, z, hxyz⟩ := G.exists_isPathGraph3Compl_of_not_isCompleteMultipartite h
  have sat {v} (hne : x ≠ v) (hn : ¬ G.Adj x v) : HasHajos k (G ⊔ edge x v) := by
    by_contra hh
    exact (G.lt_sup_edge x v hne hn).not_ge (hm.2 hh le_sup_left)
  obtain ⟨S, a, b, hS, hab, ha, hb, hf⟩ := added_edge hm.1 (sat hxyz.ne_fst hxyz.not_adj_fst)
  obtain ⟨T, c, d, hT, hcd, hc, hd, hg⟩ := added_edge hm.1 (sat hxyz.ne_snd hxyz.not_adj_snd)
  let := Fintype.ofFinite V
  exact hm.1 (image_witness (hS.join hT hab hcd)
    (joinHom (G := G) ⟨Subtype.val, fun {_ _} h => hf h⟩ ⟨Subtype.val, fun {_ _} h => hg h⟩
      (ha.trans hc.symm) (show G.Adj b.val d.val by simpa [hb, hd] using hxyz.adj)))

end Hajos

open Hajos in
/-- **Hajós' characterization of high chromatic number.** For a finite simple graph $G$ and a
natural number $k$, the inequality $k\leq\chi(G)$ holds exactly when some subgraph of $G$ is
$k$-constructible.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.2, Theorem 5.2.6, p. 131,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=9).
-/
public theorem le_chromaticNumber_iff_exists_hajosConstructible [Finite V] (G : SimpleGraph V)
    (k : ℕ) : k ≤ G.chromaticNumber ↔ ∃ S : G.Subgraph, S.coe.IsHajosConstructible k := by
  classical
  refine ⟨fun hχ => ?_, fun ⟨S, hS⟩ =>
    hS.le_chromaticNumber.trans (chromaticNumber_mono_of_hom S.hom)⟩
  by_contra hn
  obtain ⟨J, hGJ, hm⟩ := Finite.exists_le_maximal (p := fun H => ¬ HasHajos k H) hn
  have hJ := saturated_completeMultipartite hm
  have free : J.CliqueFree k := by
    intro t ht
    have e : (⊤ : SimpleGraph t) →g J := ⟨Subtype.val, fun {v w} hvw =>
      ht.isClique v.property w.property (fun h => hvw (Subtype.ext h))⟩
    exact hm.1 (image_witness (.complete (by simpa using ht.card_eq)) e)
  have hle := le_chromaticNumber_iff_colorable.mp (hχ.trans (chromaticNumber_mono _ hGJ)) _
    (hJ.colorable_of_cliqueFree free)
  cases k with
  | zero => exact not_cliqueFree_zero free
  | succ k => omega

end SimpleGraph

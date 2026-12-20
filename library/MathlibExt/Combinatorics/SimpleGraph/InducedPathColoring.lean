/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Induced paths forced by chromatic number

Removing the neighbors of an endpoint costs one local palette. Keep a component of the
remaining graph that still needs many colors, and attach a neighbor of the endpoint on its
boundary. The new component has no edges back to that endpoint, so no chords are introduced.
-/

namespace SimpleGraph

universe u

variable {V U : Type u} {G : SimpleGraph V} {H : SimpleGraph U}

private lemma join_colors (P : Set U) {a b : ℕ} (hP : (H.induce P).Colorable a)
    (hC : (H.induce Pᶜ).Colorable b) : H.Colorable (a + b) := by
  classical
  let f (v : U) : Fin a ⊕ Fin b := if h : v ∈ P then .inl (hP.some ⟨v, h⟩)
    else .inr (hC.some ⟨v, h⟩)
  refine ⟨Coloring.mk (fun v => finSumFinEquiv (f v)) ?_⟩
  intro v w adj eq
  have same := finSumFinEquiv.injective eq
  by_cases hv : v ∈ P <;> by_cases hw : w ∈ P <;>
    simp only [f, hv, hw, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at same
  · exact hP.some.valid (show (H.induce P).Adj ⟨v, hv⟩ ⟨w, hw⟩ from adj) same
  · exact hC.some.valid (show (H.induce Pᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from adj) same

-- Removing an a-colorable set leaves a component that still needs more than b colors.
-- An edge leaving that component must end in the removed set.
private lemma peel (con : H.Connected) (P : Set U) (hit : P.Nonempty) {a b : ℕ}
    (cheap : (H.induce P).Colorable a) (high : ¬H.Colorable (a + b)) :
    ∃ c : (H.induce Pᶜ).ConnectedComponent, ¬c.toSimpleGraph.Colorable b ∧
      ∃ y ∈ P, ∃ v : c, H.Adj y v.val.val := by
  classical
  have bad : ¬(H.induce Pᶜ).Colorable b := fun h => high (join_colors P cheap h)
  rw [colorable_iff_forall_connectedComponent] at bad; push Not at bad
  obtain ⟨c, hc⟩ := bad; refine ⟨c, hc, ?_⟩
  obtain ⟨z, hz⟩ := hit
  let S := {v : U | ∃ hv : v ∈ Pᶜ, (⟨v, hv⟩ : ↥(Pᶜ : Set U)) ∈ c.supp}
  have first : c.out.val ∈ S := ⟨c.out.property, c.out_eq⟩
  have last : z ∉ S := fun ⟨hc', _⟩ => hc' hz
  obtain ⟨d, _, left, right⟩ :=
    (con.preconnected c.out.val z).some.exists_boundary_dart S first last
  obtain ⟨hv, mem⟩ := left
  have endP : d.snd ∈ P := by
    by_contra no
    exact right ⟨no, c.mem_supp_of_adj_mem_supp mem
      (show (H.induce Pᶜ).Adj ⟨d.fst, hv⟩ ⟨d.snd, no⟩ from d.adj)⟩
  exact ⟨d.snd, endP, ⟨⟨_, hv⟩, mem⟩, d.adj.symm⟩

private lemma prepend {m : ℕ} (p : pathGraph (m + 1) ↪g G) (x : V)
    (fresh : x ∉ Set.range p) (link : ∀ i, G.Adj x (p i) ↔ i = 0) :
    ∃ q : pathGraph (m + 2) ↪g G, q 0 = x ∧ ∀ i, q i.succ = p i := by
  let f : Fin (m + 2) → V := Fin.cons x (fun i => p i)
  refine ⟨⟨⟨f, Fin.cons_injective_of_injective fresh p.injective⟩, ?_⟩, rfl, fun _ => rfl⟩
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [f]
  · change G.Adj x (p j) ↔ _
    rw [link, pathGraph_adj, Fin.ext_iff]; simp only [Fin.val_zero, Fin.val_succ]; omega
  · change G.Adj (p i) x ↔ _
    rw [G.adj_comm, link, pathGraph_adj, Fin.ext_iff]; simp only [Fin.val_zero, Fin.val_succ]; omega
  · change G.Adj (p i) (p j) ↔ _
    exact p.map_rel_iff.trans (by simp [pathGraph_adj])

-- The endpoint x has a neighbor in a connected induced subgraph H not containing x.
-- All vertices after x in the resulting path belong to H.
private lemma grow {a : ℕ} (pal : ∀ x, (G.induce (G.neighborSet x)).Colorable a)
    (k : ℕ) (H : SimpleGraph U) (e : H ↪g G) (con : H.Connected) (x : V)
    (fresh : x ∉ Set.range e) (hit : ∃ w, G.Adj x (e w)) (high : ¬H.Colorable (k * a)) :
    ∃ q : pathGraph (k + 2) ↪g G, q 0 = x ∧ ∀ i : Fin (k + 1), q i.succ ∈ Set.range e := by
  classical
  induction k generalizing U x with
  | zero =>
    obtain ⟨w, edge⟩ := hit
    let p : pathGraph 1 ↪g G := ⟨⟨fun _ => e w, fun _ _ _ => Subsingleton.elim ..⟩, by
      intro i j; have eq := Subsingleton.elim i j; subst j; simp⟩
    obtain ⟨q, start, tail⟩ := prepend p x (by rintro ⟨_, eq⟩; exact fresh ⟨w, eq⟩)
      (fun i => ⟨fun _ => Fin.ext (by omega), fun _ => edge⟩)
    exact ⟨q, start, fun i => ⟨w, (tail i).symm⟩⟩
  | succ k ih =>
    let P := {w | G.Adj x (e w)}
    let f : H.induce P →g G.induce (G.neighborSet x) :=
      ⟨fun w => ⟨e w.val, w.property⟩, fun h => e.map_rel_iff'.mpr h⟩
    obtain ⟨c, bad, y, hy, v, yv⟩ := peel con P hit (Colorable.of_hom f (pal x))
      (by simpa [Nat.succ_mul, add_comm] using high)
    let j : c.toSimpleGraph ↪g H := (Embedding.induce Pᶜ).comp (Embedding.induce c.supp)
    obtain ⟨p, start, tail⟩ := ih c.toSimpleGraph (e.comp j) c.connected_toSimpleGraph (e y)
      (by rintro ⟨w, eq⟩; have eq' : w.val.val = y := e.injective eq
          exact w.val.property (eq'.symm ▸ hy))
      ⟨v, e.map_rel_iff'.mpr yv⟩ bad
    have inside (i) : p i ∈ Set.range e := by
      refine Fin.cases (start ▸ ⟨y, rfl⟩) (fun i => ?_) i
      obtain ⟨w, eq⟩ := tail i; exact ⟨j w, eq⟩
    obtain ⟨q, root, suf⟩ := prepend p x
      (by rintro ⟨i, rfl⟩; exact fresh (inside i)) (by
        intro i; refine Fin.cases (by simp [start, show G.Adj x (e y) from hy]) (fun i => ?_) i
        obtain ⟨w, eq⟩ := tail i
        have no : ¬G.Adj x ((e.comp j) w) := w.val.property
        rw [eq] at no; simp [no])
    exact ⟨q, root, fun i => suf i ▸ inside i⟩

private lemma nontrivial_of_high {b : ℕ} (hb : 1 ≤ b) (h : ¬H.Colorable b) : Nontrivial U := by
  cases subsingleton_or_nontrivial U with
  | inr yes => exact yes
  | inl small =>
    apply False.elim (h _)
    exact (colorable_one_iff.mpr (eq_bot_iff_forall_not_adj.mpr
      fun i j adj => adj.ne (Subsingleton.elim i j))).mono hb

/-- **A long induced path starting at a prescribed vertex.** Let $t\ge4$ and $a\ge1$.
If a connected simple graph is not $(t-2)a$-colorable but every open neighborhood is
$a$-colorable, then each vertex starts an induced path on $t$ vertices.

Source: M. Bonamy et al., *Degeneracy of $P_t$-free and $C_{\ge t}$-free graphs with no large
complete bipartite subgraphs*, [§1, p. 2](https://arxiv.org/pdf/2012.03686#page=2), for the
finite forbidden-path coloring bound. The prescribed endpoint, local palette hypothesis and
formulation without finiteness are not stated there and are proved here. -/
public theorem Connected.exists_rooted_inducedPath_of_not_colorable (con : G.Connected)
    {t a : ℕ} (ht : 4 ≤ t) (ha : 1 ≤ a) (pal : ∀ v, (G.induce (G.neighborSet v)).Colorable a)
    (high : ¬G.Colorable ((t - 2) * a)) (x : V) :
    ∃ p : pathGraph t ↪g G, p ⟨0, by omega⟩ = x := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
  have cap : (k + 4 - 2) * a = a + (k + 1) * a := by simp [Nat.succ_mul, Nat.add_comm]
  rw [cap] at high
  have hb : 1 ≤ (k + 1) * a := Nat.mul_pos (by omega) ha
  have := nontrivial_of_high (by omega) high
  obtain ⟨v, edge⟩ := con.preconnected.exists_adj_of_nontrivial x
  obtain ⟨c, bad, y, hy, w, yw⟩ := peel con (G.neighborSet x) ⟨v, edge⟩ (pal x) high
  let j : c.toSimpleGraph ↪g G := (Embedding.induce _).comp (Embedding.induce c.supp)
  have anti (z : c) : ¬G.Adj x (j z) := z.val.property
  -- In the complement of its open neighborhood x is isolated, whereas this component
  -- is not even one-colorable. Thus it does not contain the desired root.
  have notx (z : c) : j z ≠ x := by
    have := nontrivial_of_high hb bad
    obtain ⟨u, zu⟩ := c.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial z
    intro eq; have edge : G.Adj (j z) (j u) := j.map_rel_iff'.mpr zu
    rw [eq] at edge; exact anti u edge
  obtain ⟨p, root, tail⟩ := grow pal (k + 1) c.toSimpleGraph j c.connected_toSimpleGraph y
    (by rintro ⟨z, eq⟩; exact anti z (eq.symm ▸ hy)) ⟨w, yw⟩ bad
  obtain ⟨q, first, _⟩ := prepend p x (by
    rintro ⟨i, eq⟩; revert eq; refine Fin.cases ?_ (fun i => ?_) i
    · rw [root]; exact (show G.Adj x y from hy).ne.symm
    · obtain ⟨z, eq⟩ := tail i; rw [← eq]; exact notx z) (by
    intro i; refine Fin.cases (by simp [root, show G.Adj x y from hy]) (fun i => ?_) i
    obtain ⟨z, eq⟩ := tail i; rw [← eq]; simp [anti])
  exact ⟨q, first⟩

private lemma colors_of_local {t a : ℕ} (ht : 4 ≤ t) (ha : 1 ≤ a)
    (free : ¬pathGraph t ⊴ G) (pal : ∀ x, (G.induce (G.neighborSet x)).Colorable a) :
    G.Colorable ((t - 2) * a) := by
  apply colorable_iff_forall_connectedComponent.mpr; intro c; by_contra high
  let j : c.toSimpleGraph ↪g G := Embedding.induce c.supp
  have localPal (v : c) : (c.toSimpleGraph.induce (c.toSimpleGraph.neighborSet v)).Colorable a := by
    exact Colorable.of_hom ⟨fun w => ⟨j w.val, w.property⟩, fun h => j.map_rel_iff'.mpr h⟩
      (pal (j v))
  obtain ⟨p, _⟩ := c.connected_toSimpleGraph.exists_rooted_inducedPath_of_not_colorable ht ha
    localPal high ⟨c.out, c.out_eq⟩
  exact free ⟨j.comp p⟩

private lemma palette {t : ℕ} (ht : 4 ≤ t) (w : ℕ) (forbid : ¬pathGraph t ⊴ G)
    (clique : G.CliqueFree (w + 2)) : G.Colorable ((t - 2) ^ w) := by
  induction w generalizing V with
  | zero => simpa only [pow_zero, colorable_one_iff] using cliqueFree_two.mp clique
  | succ w ih =>
    rw [pow_succ, Nat.mul_comm]
    apply colors_of_local ht (Nat.pow_pos (by omega)) forbid; intro x
    apply ih
    · exact fun ⟨f⟩ => forbid ⟨(Embedding.induce _).comp f⟩
    · apply (G.cliqueFree_induce_iff _ _).mpr
      have c := CliqueFreeOn.of_succ G ((G.cliqueFreeOn_univ).mpr clique) (Set.mem_univ x)
      simpa using c

/-- **Chromatic bound for graphs with no induced path on $t$ vertices.** For $t\ge4$, a finite
simple graph with no induced copy of $P_t$ has chromatic number at most
$(t-2)^{\omega(G)-1}$, where $\omega(G)$ is the clique number. For the empty graph, the
exponent is taken to be zero.

Source: M. Bonamy et al., *Degeneracy of $P_t$-free and $C_{\ge t}$-free graphs with no large
complete bipartite subgraphs*, [§1, p. 2](https://arxiv.org/pdf/2012.03686#page=2), attributing
the base $t-2$ to S. Gravier, C. T. Hoàng and F. Maffray, improving A. Gyárfás's base $t-1$.
The empty-graph convention is not stated there and is handled separately here. -/
public theorem chromaticNumber_le_of_no_inducedPath [Finite V] {t : ℕ} (ht : 4 ≤ t)
    (free : ¬pathGraph t ⊴ G) : G.chromaticNumber ≤ ((t - 2) ^ (G.cliqueNum - 1) : ℕ) := by
  apply chromaticNumber_le_iff_colorable.mpr
  cases isEmpty_or_nonempty V with
  | inl h => exact .of_isEmpty _
  | inr h =>
    apply palette ht _ free; intro s clique
    have := clique.isClique.card_le_cliqueNum
    have := clique.card_eq; have := G.cliqueNum_ne_zero_of_finite; omega

end SimpleGraph

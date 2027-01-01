/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.Vizing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Push

/-!
# Edge colorings with as many colors as the maximum degree

Vizing's theorem colors the edges of a finite simple graph of maximum degree at most `D` with
`D + 1` colors. This file proves the sharpening to `D` colors when the vertices of degree `D`
are sparse.

## Main results

* `fournier`: if every vertex has degree at most `D` and the vertices of degree `D` induce an
  acyclic subgraph, then the graph has a proper edge coloring with `D` colors
  (J.-C. Fournier, 1973 (not read; unverified)).
* `vizing_of_card_filter_degree_eq_le_two`: if every vertex has degree at most `D` and at most two
  vertices have degree `D`, then the graph has a proper edge coloring with `D` colors
  (V. G. Vizing, 1965 (not read; unverified)). This is the second part of Theorem 4.5 in
  D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
  Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (numbering as in
  arXiv:2101.04698v2).

## Implementation notes

Both results follow from the extension lemma
`exists_isProperSym2Coloring_of_deleteIncidenceSet` of Ehrenfeucht, Faber and Kierstead
(not read; unverified), proved in `MathlibExt.Combinatorics.SimpleGraph.Vizing`: remove the
edges at a vertex `x` of positive degree that has at most one neighbor of degree `D`, color the
rest by induction on the number of edges, and use the lemma to obtain a coloring of the full
graph, possibly recoloring earlier edges. When some vertex has degree
`D`, a vertex `x` of degree `D` with at most one neighbor of degree `D` exists because a finite
nonempty acyclic graph has a vertex of degree at most one.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted

/-- **Acyclic graphs have a vertex of degree at most one.** Let $\Gamma$ be an acyclic simple
graph on a finite nonempty vertex set $W$. Then some vertex $x \in W$ satisfies
$\deg_\Gamma(x) \le 1$. -/
private theorem exists_degree_le_one_of_isAcyclic {W : Type*} [Fintype W] [Nonempty W]
    {Γ : _root_.SimpleGraph W} [DecidableRel Γ.Adj] (h : Γ.IsAcyclic) :
    ∃ x, Γ.degree x ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hE := h.ncard_edgeSet_add_one_le_card
  have hsum := Γ.sum_degrees_eq_twice_card_edges
  have hle : ∑ _x : W, 2 ≤ ∑ x, Γ.degree x :=
    Finset.sum_le_sum fun x _ => Nat.succ_le_of_lt (hcon x)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [Nat.card_eq_fintype_card] at hE
  have hncard : Γ.edgeSet.ncard = Γ.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- The inductive core of `fournier`, for `k + 1` colors and colorings of unordered pairs:
strong induction on the number of edges. -/
private theorem exists_isProperSym2Coloring_of_isAcyclic {V : Type*} [Fintype V] (k : ℕ) :
    ∀ n : ℕ, ∀ (G : _root_.SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = n →
      (∀ u, G.degree u ≤ k + 1) → (G.induce {v | G.degree v = k + 1}).IsAcyclic →
      ∃ c : Sym2 V → Fin (k + 1), IsProperSym2Coloring G c := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ hcard hdeg hacyc
    by_cases hzero : ∀ u, G.degree u = 0
    · refine ⟨fun _ => 0, fun {x y z} h1 _ _ => ?_⟩
      have hpos : 0 < G.degree x :=
        (SimpleGraph.degree_pos_iff_exists_adj G x).mpr ⟨y, h1⟩
      rw [hzero x] at hpos
      exact (lt_irrefl 0 hpos).elim
    · push Not at hzero
      obtain ⟨x, hxpos, huniq⟩ : ∃ x, 0 < G.degree x ∧
          ∀ u1 u2, G.Adj x u1 → G.Adj x u2 → G.degree u1 = k + 1 →
            G.degree u2 = k + 1 → u1 = u2 := by
        by_cases hS : ∃ v, G.degree v = k + 1
        · obtain ⟨v0, hv0⟩ := hS
          have : Nonempty {v | G.degree v = k + 1} := ⟨⟨v0, hv0⟩⟩
          obtain ⟨⟨x, hx⟩, hxdeg⟩ := exists_degree_le_one_of_isAcyclic hacyc
          have hx' : G.degree x = k + 1 := hx
          refine ⟨x, by omega, fun u1 u2 h1 h2 hd1 hd2 => ?_⟩
          have hm1 : (⟨u1, hd1⟩ : {v | G.degree v = k + 1}) ∈
              (G.induce {v | G.degree v = k + 1}).neighborFinset ⟨x, hx⟩ := by
            rw [SimpleGraph.mem_neighborFinset]
            simpa using h1
          have hm2 : (⟨u2, hd2⟩ : {v | G.degree v = k + 1}) ∈
              (G.induce {v | G.degree v = k + 1}).neighborFinset ⟨x, hx⟩ := by
            rw [SimpleGraph.mem_neighborFinset]
            simpa using h2
          have hone : ((G.induce {v | G.degree v = k + 1}).neighborFinset ⟨x, hx⟩).card ≤ 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact hxdeg
          have heq := Finset.card_le_one.mp hone _ hm1 _ hm2
          exact congrArg Subtype.val heq
        · push Not at hS
          obtain ⟨x, hx⟩ := hzero
          exact ⟨x, Nat.pos_of_ne_zero hx, fun u1 _ _ _ hd1 _ => (hS u1 hd1).elim⟩
      have hcard0 : (G.deleteIncidenceSet x).edgeFinset.card < n := by
        have hdel := SimpleGraph.card_edgeFinset_deleteIncidenceSet G x
        have hle : G.degree x ≤ G.edgeFinset.card :=
          SimpleGraph.degree_le_card_edgeFinset G x
        omega
      have hle' : ∀ u, (G.deleteIncidenceSet x).degree u ≤ G.degree u := fun u =>
        SimpleGraph.degree_le_of_le (SimpleGraph.deleteIncidenceSet_le G x)
      have hdeg0 : ∀ u, (G.deleteIncidenceSet x).degree u ≤ k + 1 :=
        fun u => (hle' u).trans (hdeg u)
      have hsubS : ∀ a, (G.deleteIncidenceSet x).degree a = k + 1 → G.degree a = k + 1 := by
        intro a ha
        have h1 := hle' a
        have h2 := hdeg a
        omega
      let f : (G.deleteIncidenceSet x).induce {v | (G.deleteIncidenceSet x).degree v = k + 1} →g
          G.induce {v | G.degree v = k + 1} :=
        { toFun := fun a => ⟨a.1, hsubS a.1 a.2⟩
          map_rel' := fun {_ _} hab => SimpleGraph.deleteIncidenceSet_le G x hab }
      have hacyc0 : ((G.deleteIncidenceSet x).induce
          {v | (G.deleteIncidenceSet x).degree v = k + 1}).IsAcyclic :=
        hacyc.comap f fun a b hab => by
          have h := congrArg Subtype.val hab
          exact Subtype.ext h
      obtain ⟨c0, hc0⟩ := ih _ hcard0 (G.deleteIncidenceSet x) rfl hdeg0 hacyc0
      exact exists_isProperSym2Coloring_of_deleteIncidenceSet (K := Fin (k + 1)) x ⟨c0, hc0⟩
        (by rw [Fintype.card_fin]; exact hdeg x)
        (fun u _ => by rw [Fintype.card_fin]; exact hdeg u)
        (by simpa only [Fintype.card_fin] using huniq)

/--
**Fournier's theorem.** Let $G$ be a simple graph on a finite vertex set $V$, let $\Delta(G)$
be its maximum degree, and let $D \in \mathbb{N}$ satisfy $\Delta(G) \le D$. If the subgraph of
$G$ induced on the vertices of degree exactly $D$ is acyclic, then $G$ has a proper edge
coloring with $D$ colors: there is an assignment of colors from $\{0, 1, \dots, D - 1\}$ to the
edges of $G$ such that any two distinct edges sharing a vertex receive different colors.

Fournier states the case $\Delta(G) = D$ (not read; unverified); the case $\Delta(G) < D$,
where no vertex has degree $D$, is derived here.

Source: [J.-C. Fournier, *Colorations des arêtes d'un graphe*][fournier1973colorations]
(not read; unverified).
-/
theorem fournier :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (D : ℕ),
      G.maxDegree ≤ D → (G.induce {v | G.degree v = D}).IsAcyclic →
      ∃ C : G.EdgeLabeling (Fin D), IsProperEdgeColoring C := by
  intro V G _ _ D hmax hacyc
  have hdeg : ∀ u, G.degree u ≤ D := fun u => (G.degree_le_maxDegree u).trans hmax
  rcases D with _ | k
  · have hnoadj : ∀ a b, ¬ G.Adj a b := by
      intro a b hab
      have hpos : 0 < G.degree a := (SimpleGraph.degree_pos_iff_exists_adj G a).mpr ⟨b, hab⟩
      have h0 := hdeg a
      omega
    have hE : G.edgeSet → False := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => exact hnoadj a b (G.mem_edgeSet.mp he)
    exact ⟨fun e => (hE e).elim, fun {_ _ _} h₁ _ _ => (hnoadj _ _ h₁).elim⟩
  · obtain ⟨c, hc⟩ := exists_isProperSym2Coloring_of_isAcyclic k _ G rfl hdeg hacyc
    exact ⟨fun e : G.edgeSet => c e.val, isProperEdgeColoring_of_isProperSym2Coloring hc⟩

/--
**Vizing's theorem for at most two vertices of maximum degree.** Let $G$ be a simple graph on a
finite vertex set $V$, let $\Delta(G)$ be its maximum degree, and let $D \in \mathbb{N}$ satisfy
$\Delta(G) \le D$. If at most two vertices of $G$ have degree exactly $D$, then $G$ has a proper
edge coloring with $D$ colors: there is an assignment of colors from $\{0, 1, \dots, D - 1\}$ to
the edges of $G$ such that any two distinct edges sharing a vertex receive different colors.

Sources:
- [V. G. Vizing, *The chromatic class of a multigraph*][vizing1965chromatic]
  (not read; unverified).
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.5, second part)][kang2023efl].
-/
theorem vizing_of_card_filter_degree_eq_le_two :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (D : ℕ),
      G.maxDegree ≤ D → (Finset.univ.filter fun v => G.degree v = D).card ≤ 2 →
      ∃ C : G.EdgeLabeling (Fin D), IsProperEdgeColoring C := by
  intro V G _ _ D hmax hcard
  classical
  refine fournier G D hmax (SimpleGraph.IsAcyclic.of_card_le_two ?_)
  have hfin : Fintype.card {v | G.degree v = D} =
      (Finset.univ.filter fun v => G.degree v = D).card := by
    rw [Fintype.card_subtype]
    rfl
  rw [ENat.card_eq_coe_fintype_card, hfin]
  exact_mod_cast hcard

end MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.MaximumMatching
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sets

/-!
# The first player wins undirected vertex geography from v iff every largest matching covers v

Who wins this game on a graph? A token starts at a vertex $v$ of a finite simple graph; the players
in turn move it along an edge to a vertex not visited before; who cannot move loses. The player who
moves first wins exactly when every matching of largest size contains an edge at $v$. For instance,
on the path with vertices $0, 1, 2$ the first player wins from the middle vertex and loses from an
end, and on the cycle with $5$ vertices the first player loses from every vertex.

**Setting.** Graphs are Mathlib's simple graphs on a finite set of vertices, and matchings are
Mathlib's matchings: subgraphs in which every vertex has exactly one neighbor. The size of a
matching is its number of edges, and the matchings of largest size are the maximum matchings of
`IsMaximumMatching`. Winning positions are defined by recursion on a fuel, and once the
fuel is at least the number of unvisited vertices its value does not matter; the theorem on the
first player uses the number of vertices as fuel.

* `Wins`: the player to move wins, with the token on a vertex and a set of visited vertices.
* `wins_congr_fuel`: once the fuel is at least the number of unvisited vertices, its value does not
  matter.
* `wins_iff`: the first player wins from $v$ exactly when every matching of largest size covers $v$.

## References

* A. S. Fraenkel, E. R. Scheinerman and D. Ullman, *Undirected edge geography*, Theoretical Computer
  Science 112 (1993).
-/

@[expose] public section

namespace MathlibExt.GameTheory.UndirectedVertexGeography

open Finset SimpleGraph MathlibExt.Combinatorics.Matching

variable {V : Type*} (G : SimpleGraph V)

/-- **Winning positions of undirected vertex geography, with a fuel.** For a simple graph $G$, a
natural number $k$ (the fuel), a vertex $u$ (the position of the token) and a finite set $S$ of
vertices (the visited vertices), $\mathrm{Wins}(k, u, S)$ is defined by recursion on $k$:
$\mathrm{Wins}(0, u, S)$ is false, and $\mathrm{Wins}(k + 1, u, S)$ holds exactly when some
neighbor $w$ of $u$ in $G$ with $w \notin S$ has $\mathrm{Wins}(k, w, S \cup \{w\})$ false.

Read as a game, the player to move wins when they can move the token along an edge to a vertex not
visited before from which the opponent does not win; a player with no such move, or with no fuel
left, loses. Once the fuel is at least the number of unvisited vertices its value does not matter,
so with the number of vertices as fuel and the start vertex as the
only visited vertex the fuel never runs out.

Source: the game of A. S. Fraenkel, E. R. Scheinerman and D. Ullman, *Undirected edge geography*,
Theoretical Computer Science 112 (1993); introduced here as notation, with the recursion of the
Geography game on directed graphs. -/
def Wins [DecidableEq V] : ℕ → V → Finset V → Prop
  | 0, _, _ => False
  | k + 1, u, S => ∃ w, G.Adj u w ∧ w ∉ S ∧ ¬ Wins k w (insert w S)

/-- **Winning positions of undirected vertex geography are decidable** on a graph with decidable
adjacency and a finite set of vertices with decidable equality.

Source: introduced here, for computation. -/
instance instDecidableWins [DecidableEq V] [Fintype V] [DecidableRel G.Adj] :
    ∀ k u S, Decidable (Wins G k u S)
  | 0, _, _ => isFalse id
  | k + 1, u, S =>
    have := fun w => instDecidableWins k w (insert w S)
    decidable_of_iff (∃ w, G.Adj u w ∧ w ∉ S ∧ ¬ Wins G k w (insert w S)) Iff.rfl

section Matchings

variable [Finite V]

-- The matchings of `G` whose vertices lie in `U`.
private def MatchIn (U : Finset V) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ M.verts ⊆ ↑U

-- The largest number of edges of a matching whose vertices lie in `U`.
private noncomputable def nu (U : Finset V) : ℕ :=
  sSup {k | ∃ M, MatchIn G U M ∧ M.edgeSet.ncard = k}

-- The numbers of edges of matchings are bounded.
private theorem bdd (U : Finset V) : BddAbove {k | ∃ M, MatchIn G U M ∧ M.edgeSet.ncard = k} := by
  refine ⟨Nat.card (Sym2 V), ?_⟩
  rintro k ⟨M, -, rfl⟩
  calc M.edgeSet.ncard ≤ (Set.univ : Set (Sym2 V)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card (Sym2 V) := Set.ncard_univ _

-- Every matching in `U` has at most `nu U` edges.
private theorem le_nu {U : Finset V} {M : G.Subgraph} (hM : MatchIn G U M) :
    M.edgeSet.ncard ≤ nu G U :=
  le_csSup (bdd G U) ⟨M, hM, rfl⟩

-- Some matching in `U` has `nu U` edges.
private theorem exists_nu (U : Finset V) : ∃ M, MatchIn G U M ∧ M.edgeSet.ncard = nu G U := by
  have h0 : (0 : ℕ) ∈ {k | ∃ M, MatchIn G U M ∧ M.edgeSet.ncard = k} :=
    ⟨⊥, ⟨fun v hv => by simp at hv, by simp⟩, by simp⟩
  exact Nat.sSup_mem ⟨0, h0⟩ (bdd G U)

-- `nu` is monotone.
private theorem nu_mono {U U' : Finset V} (h : U ⊆ U') : nu G U ≤ nu G U' := by
  obtain ⟨M, hM, hc⟩ := exists_nu G U
  rw [← hc]
  exact le_nu G ⟨hM.1, hM.2.trans (by exact_mod_cast h)⟩

-- A matching in a set of one vertex has no edge.
private theorem nu_singleton (u : V) : nu G {u} = 0 := by
  obtain ⟨M, hM, hc⟩ := exists_nu G {u}
  rw [← hc, Set.ncard_eq_zero]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
    intro hab
    have ha := hM.2 hab.fst_mem
    have hb := hM.2 hab.snd_mem
    simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
    exact G.ne_of_adj hab.adj_sub (ha.trans hb.symm)

-- Adding the edge `uw` to a matching in `A.erase w`, with `u ∉ A`, gives a matching in
-- `insert u A` with one more edge.
private theorem nu_insert_ge [DecidableEq V] {A : Finset V} {u w : V} (hu : u ∉ A) (hw : w ∈ A)
    (huw : G.Adj u w) : nu G (A.erase w) + 1 ≤ nu G (insert u A) := by
  obtain ⟨N, hN, hc⟩ := exists_nu G (A.erase w)
  have hdisj : Disjoint N.support (G.subgraphOfAdj huw).support := by
    rw [hN.1.support_eq_verts, (Subgraph.IsMatching.subgraphOfAdj huw).support_eq_verts,
      subgraphOfAdj_verts, Set.disjoint_right]
    intro x hx hxN
    have := hN.2 hxN
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at this
    rcases hx with rfl | rfl
    · exact hu this.1
    · exact this.2 rfl
  have hM : MatchIn G (insert u A) (N ⊔ G.subgraphOfAdj huw) := by
    refine ⟨hN.1.sup (Subgraph.IsMatching.subgraphOfAdj huw) hdisj, ?_⟩
    rw [Subgraph.verts_sup, subgraphOfAdj_verts]
    refine Set.union_subset (hN.2.trans ?_) ?_
    · intro x hx
      simp only [coe_erase, Set.mem_sdiff, mem_coe] at hx
      simp [hx.1]
    · intro x hx
      rcases hx with rfl | rfl <;> simp [hw]
  have hnot : s(u, w) ∉ N.edgeSet := fun h => by
    have := hN.2 (N.edge_vert h)
    simp only [coe_erase, Set.mem_sdiff, mem_coe] at this
    exact hu this.1
  have h := le_nu G hM
  rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
    Set.ncard_insert_of_notMem hnot (Set.toFinite _), hc] at h
  exact h

-- Removing the edge at `u` from a largest matching in `insert u A` that covers `u` gives a
-- matching in `A.erase w`, where `w` is the partner of `u`, with one edge less.
private theorem exists_erase [DecidableEq V] {A : Finset V} {u : V} (hu : u ∉ A)
    (hlt : nu G A < nu G (insert u A)) :
    ∃ w ∈ A, G.Adj u w ∧ nu G A ≤ nu G (A.erase w) := by
  obtain ⟨M, hM, hc⟩ := exists_nu G (insert u A)
  have huM : u ∈ M.verts := by
    by_contra h
    have hA : MatchIn G A M := ⟨hM.1, fun x hx => by
      have := hM.2 hx
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at this
      rcases this with rfl | hx'
      · exact absurd hx h
      · exact hx'⟩
    have := le_nu G hA
    omega
  obtain ⟨w, hw, hwu⟩ := hM.1 huM
  have hGuw : G.Adj u w := hw.adj_sub
  have hwA : w ∈ A := by
    have := hM.2 hw.snd_mem
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at this
    rcases this with h | h
    · exact absurd h.symm (G.ne_of_adj hGuw)
    · exact h
  -- an edge of the matching at `u` or at `w` is the edge `uw`
  have hedge : ∀ a b, M.Adj a b → (a = u ∨ a = w) → s(a, b) = s(u, w) := by
    rintro a b hab (rfl | rfl)
    · rw [hM.1.eq_of_adj_left hab hw]
    · rw [hM.1.eq_of_adj_left hab hw.symm, Sym2.eq_swap]
  set M' := M.deleteVerts {u, w} with hM'
  have hM'm : MatchIn G (A.erase w) M' := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [Subgraph.deleteVerts_verts] at hx
      obtain ⟨hxM, hxuw⟩ := hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxuw
      obtain ⟨y, hy, hyu⟩ := hM.1 hxM
      refine ⟨y, Subgraph.deleteVerts_adj.2 ⟨hxM, ?_, hy.snd_mem, ?_, hy⟩, fun z hz => ?_⟩
      · simp [hxuw.1, hxuw.2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        constructor
        · intro hyu'
          rw [hyu'] at hy
          exact hxuw.2 (hwu x hy.symm)
        · intro hyw
          rw [hyw] at hy
          exact hxuw.1 (hM.1.eq_of_adj_right hy hw)
      · exact hyu z (Subgraph.deleteVerts_adj.1 hz).2.2.2.2
    · rw [Subgraph.deleteVerts_verts] at hx
      obtain ⟨hxM, hxuw⟩ := hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxuw
      have := hM.2 hxM
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at this
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff]
      rcases this with h | h
      · exact absurd h hxuw.1
      · exact ⟨h, hxuw.2⟩
  have hedges : M'.edgeSet = M.edgeSet \ {s(u, w)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [hM', Subgraph.mem_edgeSet, Subgraph.deleteVerts_adj, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨-, ⟨hau, haw⟩, -, -, hab⟩
        refine ⟨hab, fun h => ?_⟩
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hau h1
        · exact haw h1
      · rintro ⟨hab, hne⟩
        have ha : ¬ (a = u ∨ a = w) := fun h => hne (hedge a b hab h)
        have hb : ¬ (b = u ∨ b = w) := fun h =>
          hne (by rw [Sym2.eq_swap]; exact hedge b a hab.symm h)
        simp only [not_or] at ha hb
        exact ⟨hab.fst_mem, ha, hab.snd_mem, hb, hab⟩
  have hcard : M'.edgeSet.ncard = M.edgeSet.ncard - 1 := by
    rw [hedges, Set.ncard_sdiff_singleton_of_mem (show s(u, w) ∈ M.edgeSet from hw)]
  have := le_nu G hM'm
  exact ⟨w, hwA, hGuw, by omega⟩

end Matchings

-- The game from `u` with visited set `S` is won exactly when `nu` drops on removing `u`.
private theorem wins_iff_nu [DecidableEq V] [Fintype V] :
    ∀ k (u : V) (S : Finset V), u ∈ S → #Sᶜ ≤ k →
      (Wins G k u S ↔ nu G Sᶜ < nu G (insert u Sᶜ)) := by
  intro k
  induction k with
  | zero =>
    intro u S hu hk
    have hS : Sᶜ = ∅ := card_eq_zero.1 (Nat.le_zero.1 hk)
    simp [Wins, hS, nu_singleton]
  | succ k ih =>
    intro u S hu hk
    have hu' : u ∉ Sᶜ := by simpa using hu
    simp only [Wins]
    constructor
    · rintro ⟨w, huw, hwS, hlose⟩
      have hwc : w ∈ Sᶜ := by simpa using hwS
      have hcompl : (insert w S)ᶜ = Sᶜ.erase w := by
        ext x; simp
      rw [ih w (insert w S) (mem_insert_self _ _) (by rw [hcompl, card_erase_of_mem hwc]; omega),
        hcompl, insert_erase hwc, not_lt] at hlose
      exact lt_of_le_of_lt hlose (Nat.lt_of_succ_le (nu_insert_ge G hu' hwc huw))
    · intro hlt
      obtain ⟨w, hwc, huw, hle⟩ := exists_erase G hu' hlt
      have hwS : w ∉ S := by simpa using hwc
      have hcompl : (insert w S)ᶜ = Sᶜ.erase w := by
        ext x; simp
      refine ⟨w, huw, hwS, ?_⟩
      rw [ih w (insert w S) (mem_insert_self _ _) (by rw [hcompl, card_erase_of_mem hwc]; omega),
        hcompl, insert_erase hwc, not_lt]
      exact hle

/-- **Once the fuel is at least the number of unvisited vertices, its value does not matter.** For a
finite simple graph, a vertex $u$ in a finite set $S$ of visited vertices, and two fuels $k$ and
$k'$ that are both at least the number of vertices outside $S$, $\mathrm{Wins}(k, u, S)$ holds
exactly when $\mathrm{Wins}(k', u, S)$ holds.

Source: derived here. -/
theorem wins_congr_fuel [DecidableEq V] [Fintype V] {u : V} {S : Finset V} (hu : u ∈ S) {k k' : ℕ}
    (hk : #Sᶜ ≤ k) (hk' : #Sᶜ ≤ k') : Wins G k u S ↔ Wins G k' u S := by
  rw [wins_iff_nu G k u S hu hk, wins_iff_nu G k' u S hu hk']

/-- **On a finite simple graph, the first player wins undirected vertex geography from $v$ exactly
when every matching of largest size covers $v$.** A token starts at $v$, which counts as visited;
the players in turn move it along an edge to a vertex not visited before; who cannot move loses. The
first player wins, $\mathrm{Wins}(|V|, v, \{v\})$, if and only if every matching $M$ of $G$ whose
number of edges is the largest among the matchings of $G$ has $v$ among its vertices.

Source: in substance, A. S. Fraenkel, E. R. Scheinerman and D. Ullman, *Undirected edge
geography*, Theoretical Computer Science 112 (1993). Derived here: this statement. -/
theorem wins_iff [DecidableEq V] [Fintype V] (v : V) :
    Wins G (Fintype.card V) v {v} ↔ ∀ M : G.Subgraph, IsMaximumMatching G M → v ∈ M.verts := by
  have huniv : insert v ({v} : Finset V)ᶜ = univ := by
    ext x
    by_cases hx : x = v <;> simp [hx]
  rw [wins_iff_nu G _ v {v} (mem_singleton_self v) (card_le_univ _), huniv]
  constructor
  · rintro hlt M ⟨hM, hmax⟩
    by_contra hv
    have hMv : MatchIn G {v}ᶜ M := ⟨hM, fun x hx => by
      simp only [coe_compl, coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      exact hv hx⟩
    obtain ⟨M0, hM0, hc0⟩ := exists_nu G univ
    have h1 := hmax M0 hM0.1
    have h2 := le_nu G hMv
    omega
  · intro h
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨N, hN, hc⟩ := exists_nu G {v}ᶜ
    have hmax : ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ N.edgeSet.ncard := by
      intro M' hM'
      have := le_nu G (U := univ) ⟨hM', by simp⟩
      omega
    have hv := hN.2 (h N ⟨hN.1, hmax⟩)
    simp at hv

end MathlibExt.GameTheory.UndirectedVertexGeography

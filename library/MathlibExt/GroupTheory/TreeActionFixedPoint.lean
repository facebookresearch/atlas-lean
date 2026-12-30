/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SchottkyTreeAction

/-!
# Groups acting on a tree with a bounded orbit

Consider the vertices whose largest distance to a bounded orbit is least. A vertex between two
others on a path of the tree is closer to every vertex than one of these two. So two different
vertices of this kind are adjacent, and there are at most two, because a tree has no triangles.
The group permutes them. The orbits of a finite group are finite, hence bounded.
-/

open CerednikDrinfeld.Mumford (GraphAction)

namespace SimpleGraph

/- If two vertices of a tree are different and not adjacent, some vertex is closer to every vertex
than one of the two. -/
private theorem IsTree.exists_dist_lt {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    (hxy : x ≠ y) (h : ¬T.Adj x y) :
    ∃ z, ∀ o, T.dist o z < T.dist o x ∨ T.dist o z < T.dist o y := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hxz q =>
    refine ⟨z, fun o => ?_⟩
    obtain ⟨r, hr⟩ := hT.connected.exists_walk_length_eq_dist o x
    obtain ⟨s, hs⟩ := hT.connected.exists_walk_length_eq_dist o y
    -- The path from `x` to `y` is unique, so every walk from `x` to `y` goes through `z`.
    have hz : z ∈ (r.reverse.append s).support := by
      apply Walk.support_bypass_subset_support
      rw [(hT.existsUnique_path x y).unique (Walk.bypass_isPath _) hp]
      simp
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      exact .inl (hr ▸ (T.dist_le _).trans_lt (Walk.length_takeUntil_lt_length hz hxz.ne'))
    · exact .inr (hs ▸ (T.dist_le _).trans_lt
        (Walk.length_takeUntil_lt_length hz fun e => h (e ▸ hxz)))

/-- **A group acting on a tree with a bounded orbit fixes a vertex or an edge.** Let a group $G$
act by graph automorphisms on a tree $T$, a connected undirected simple graph without cycles.
Suppose that the distances from a vertex $v_0$ to the vertices $g v_0$, for $g$ in $G$, are bounded.
Then some vertex of $T$ is fixed by every element of $G$, or some edge $\{v, w\}$ of $T$ is mapped
to itself by every element of $G$, possibly with its ends exchanged. Every finite orbit is bounded.

See also Jean-Pierre Serre, Trees, Springer Monographs in Mathematics, Springer (2003) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem IsTree.exists_fixed_vertex_or_edge_of_bddAbove {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {G : Type*} [Group G] [MulAction G V] [GraphAction G T] {v₀ : V}
    (hb : BddAbove (Set.range fun g : G => T.dist v₀ (g • v₀))) :
    (∃ v : V, ∀ g : G, g • v = v) ∨
      ∃ v w : V, T.Adj v w ∧ ∀ g : G, s(g • v, g • w) = s(v, w) := by
  have hiso (g : G) (x y : V) : T.dist (g • x) (g • y) = T.dist x y :=
    Iso.dist_eq (G := T) (H := T)
      ⟨MulAction.toPerm g, ⟨fun h => by simpa using GraphAction.smul_adj g⁻¹ h,
        GraphAction.smul_adj g⟩⟩ x y
  -- `C n` contains the vertices at distance at most `n` from every vertex of the orbit.
  let C (n : ℕ) : Set V := {x | ∀ g : G, T.dist (g • v₀) x ≤ n}
  have hex : ∃ n, (C n).Nonempty :=
    hb.imp fun _ hN => ⟨v₀, fun g => T.dist_comm.trans_le (hN ⟨g, rfl⟩)⟩
  classical
  let n := Nat.find hex
  obtain ⟨x, hx⟩ : (C n).Nonempty := Nat.find_spec hex
  have hinv (h : G) {x : V} (hx : x ∈ C n) : h • x ∈ C n := fun g => by
    rw [← hiso h⁻¹, inv_smul_smul, smul_smul]
    exact hx _
  have hadj {x y : V} (hx : x ∈ C n) (hy : y ∈ C n) (hxy : x ≠ y) : T.Adj x y := by
    by_contra h
    obtain ⟨z, hz⟩ := hT.exists_dist_lt hxy h
    have hlt (g : G) : T.dist (g • v₀) z < n :=
      (hz _).elim (·.trans_le (hx g)) (·.trans_le (hy g))
    exact Nat.find_min hex (Nat.sub_one_lt_of_lt (hlt 1)) ⟨z, fun g => Nat.le_sub_one_of_lt (hlt g)⟩
  by_cases hfix : ∀ g : G, g • x = x
  · exact .inl ⟨x, hfix⟩
  obtain ⟨h, hh⟩ := not_forall.mp hfix
  have hxy := hadj hx (hinv h hx) (Ne.symm hh)
  -- A third vertex of `C n` would be adjacent to both ends of this edge.
  have hmem {w : V} (hw : w ∈ C n) : w ∈ s(x, h • x) := by
    by_contra hne
    rw [Sym2.mem_iff, not_or] at hne
    apply hT.dist_ne_of_adj w hxy
    rw [dist_eq_one_iff_adj.mpr (hadj hw hx hne.1),
      dist_eq_one_iff_adj.mpr (hadj hw (hinv h hx) hne.2)]
  exact .inr ⟨x, h • x, hxy, fun g =>
    ((Sym2.mem_and_mem_iff ((MulAction.injective g).ne (Ne.symm hh))).mp
      ⟨hmem (hinv g hx), hmem (hinv g (hinv h hx))⟩).symm⟩

/-- **A finite group acting on a tree fixes a vertex or an edge.** Let a finite group $G$ act by
graph automorphisms on a tree $T$, a connected undirected simple graph without cycles, which has at
least one vertex. Elements that exchange the two ends of an edge are allowed. Then some vertex of
$T$ is fixed by every element of $G$, or some edge $\{v, w\}$ of $T$ is mapped to itself by every
element of $G$, possibly with its ends exchanged.

See also Ian J. Leary, On finite subgroups of groups of type VF, Geometry & Topology 9 (2005),
1953–1976 (not read; unverified).
See also Christian Rosendal, A topological version of the Bergman property, Forum Mathematicum 21
(2009), 299–332 (not read; unverified).
See also Clara Löh, Geometric Group Theory, lecture notes, Universität Regensburg, July 29, 2022
(not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem IsTree.exists_fixed_vertex_or_edge_of_finite {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {G : Type*} [Group G] [Finite G] [MulAction G V] [GraphAction G T] :
    (∃ v : V, ∀ g : G, g • v = v) ∨
      ∃ v w : V, T.Adj v w ∧ ∀ g : G, s(g • v, g • w) = s(v, w) :=
  have ⟨v₀⟩ := hT.connected.nonempty
  hT.exists_fixed_vertex_or_edge_of_bddAbove (v₀ := v₀) (Set.finite_range _).bddAbove

end SimpleGraph

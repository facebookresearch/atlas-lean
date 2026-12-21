/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Iterate

/-!
# Converging paths and join sets

The join and iterated join are defined on directed graphs: the definitions do not use a
chosen entry or exit, or require the graph or the set of starting vertices to be finite.
The paths are finite directed walks and need not be simple.

## References

* Ron Cytron, Jeanne Ferrante, Barry K. Rosen, Mark N. Wegman, and F. Kenneth Zadeck,
  [Efficiently Computing Static Single Assignment Form and the Control Dependence Graph](https://doi.org/10.1145/115372.115320),
  ACM Transactions on Programming Languages and Systems 13(4), 1991, pp. 451–490,
  §2, conditions (1)–(3), p. 457, and §4.3, p. 467.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

open scoped Function

variable {V : Type*}

private def join (G : Digraph V) (S : Set V) : Set V :=
  {z | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ p q : List V,
    p.IsChainFromTo G.Adj x z ∧ q.IsChainFromTo G.Adj y z ∧
    1 < p.length ∧ 1 < q.length ∧ p.dropLast.Disjoint q.dropLast}

private theorem join_mono (G : Digraph V) : Monotone (join G) := by
  rintro S T hST z ⟨x, hx, y, hy, h⟩
  exact ⟨x, hST hx, y, hST hy, h⟩

/-- **Converging paths and join sets.** For a directed graph $G$ and a set of vertices $S$,
return $(J(S), J^+(S))$. A vertex $z$ belongs to $J(S)$ exactly when two finite directed walks
of positive edge length start at distinct vertices of $S$, both end at $z$, and no vertex
occurs at a strictly prefinal position of both walks. In particular, one walk may visit
$z$ before its last vertex, and neither walk is required to be simple. The iterated join
$J^+(S)$ is the union of the increasing stages $J_1 = J(S)$ and $J_{i+1} = J(S \cup J_i)$
for $i \ge 1$. The graph and $S$ may be infinite; no entry or exit is specified.

Source: Cytron, Ferrante, Rosen, Wegman, and Zadeck, §2, conditions (1)–(3), p. 457, and
§4.3, p. 467. -/
public def joinSets (G : Digraph V) (S : Set V) : Set V × Set V :=
  (join G S, ⋃ n : ℕ, (fun T => join G (S ∪ T))^[n] (join G S))

private theorem split_last_edge {G : Digraph V} {p : List V} {x z : V}
    (hp : p.IsChainFromTo G.Adj x z) (hpos : 1 < p.length) :
    ∃ a, p.dropLast.IsChainFromTo G.Adj x a ∧ G.Adj a z := by
  have hsplit : p.dropLast ++ [z] = p :=
    hp.getLast_eq ▸ List.dropLast_append_getLast hp.ne_nil
  have hne : p.dropLast ≠ [] := by
    intro h
    have hp' : p = [z] := by simpa only [h, List.nil_append] using hsplit.symm
    simp [hp'] at hpos
  have hc : (p.dropLast ++ [z]).IsChainFromTo G.Adj x z := hsplit.symm ▸ hp
  exact ⟨p.dropLast.getLast hne,
    ⟨hc.isChain.left_of_append, hne, by simpa only [List.head_append_left hne] using hc.head_eq,
      rfl⟩,
    hc.isChain.rel_getLast_head_of_append hne (by simp)⟩

/-- **Join membership by the last edges.** A vertex $z$ is in $J(S)$ exactly when there are
vertex-disjoint finite walks from two vertices $x,y \in S$ to predecessors $a,b$ of $z$.
The two walks include their starting and ending vertices in the disjointness check, and may
have zero edges: the edges $a \to z$ and $b \to z$ still have to be appended. Disjointness
forces $x \ne y$ (and $a \ne b$), but does not forbid one of the walks from visiting $z$. -/
public theorem mem_joinSets_fst_iff {G : Digraph V} {S : Set V} {z : V} :
    z ∈ (joinSets G S).1 ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ (a b : V) (p q : List V),
        p.IsChainFromTo G.Adj x a ∧ q.IsChainFromTo G.Adj y b ∧
        G.Adj a z ∧ G.Adj b z ∧ p.Disjoint q := by
  change z ∈ join G S ↔ _
  constructor
  · rintro ⟨x, hx, y, hy, _, p, q, hp, hq, hppos, hqpos, hd⟩
    obtain ⟨a, ha, haz⟩ := split_last_edge hp hppos
    obtain ⟨b, hb, hbz⟩ := split_last_edge hq hqpos
    exact ⟨x, hx, y, hy, a, b, _, _, ha, hb, haz, hbz, hd⟩
  · rintro ⟨x, hx, y, hy, a, b, p, q, hp, hq, haz, hbz, hd⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact hd (hp.head_eq ▸ List.head_mem hp.ne_nil) (hq.head_eq ▸ List.head_mem hq.ne_nil)
    refine ⟨x, hx, y, hy, hxy, p ++ [z], q ++ [z], hp.snoc haz, hq.snoc hbz, ?_, ?_, ?_⟩
    · simpa using hp.length_pos
    · simpa using hq.length_pos
    · simpa only [List.dropLast_concat] using hd

/-- **Least set closed under joining.** For any directed graph $G$ and set of vertices $S$,
$J^+(S)$ is the least set $T$ (under inclusion) with $J(S \cup T) \subseteq T$. -/
public theorem joinSets_snd_isLeast (G : Digraph V) (S : Set V) :
    IsLeast {T : Set V | (joinSets G (S ∪ T)).1 ⊆ T} (joinSets G S).2 := by
  let step : Set V → Set V := fun T => join G (S ∪ T)
  let stage : ℕ → Set V := fun n => step^[n] (join G S)
  have hm : Monotone step := fun _ _ h => join_mono G (Set.union_subset_union_right S h)
  have hs : Monotone stage :=
    hm.monotone_iterate_of_le_map (join_mono G Set.subset_union_left)
  change IsLeast {T : Set V | step T ⊆ T} (⋃ n, stage n)
  constructor
  · rintro z ⟨x, hx, y, hy, h⟩
    have in_stage : ∀ v ∈ S ∪ ⋃ n, stage n, ∃ n, v ∈ S ∪ stage n := by
      intro v hv
      rcases (Set.mem_union v S (⋃ n, stage n)).mp hv with hv | hv
      · exact ⟨0, Or.inl hv⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
        exact ⟨n, Or.inr hn⟩
    obtain ⟨i, hi⟩ := in_stage x hx
    obtain ⟨j, hj⟩ := in_stage y hy
    apply Set.mem_iUnion.mpr
    refine ⟨max i j + 1, ?_⟩
    change z ∈ step^[max i j + 1] (join G S)
    rw [Function.iterate_succ_apply']
    exact ⟨x, Set.union_subset_union_right S (hs (le_max_left i j)) hi,
      y, Set.union_subset_union_right S (hs (le_max_right i j)) hj, h⟩
  · intro T hT
    have hincl : ∀ n, stage n ⊆ T := by
      intro n
      induction n with
      | zero => exact (join_mono G Set.subset_union_left).trans hT
      | succ n ih =>
        change step^[n + 1] (join G S) ⊆ T
        rw [Function.iterate_succ_apply']
        exact (hm ih).trans hT
    exact Set.iUnion_subset hincl

end Cslib.Algorithms.Lean

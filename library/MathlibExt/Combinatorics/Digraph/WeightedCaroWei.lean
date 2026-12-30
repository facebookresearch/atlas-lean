/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A weighted Caro–Wei bound for directed graphs

Let `G` be a directed graph on a finite vertex type, with nonnegative weights `p` on the vertices,
and let `P i = p i + ∑ p j` over the vertices `j ≠ i` with an edge `j → i`. Some vertex set `A`
whose induced digraph, loops removed, is acyclic satisfies `∑ i, p i / P i ≤ #A`.

## Main results

* `Digraph.exists_isAcyclic_sum_div_le_card`: the bound, with acyclicity in the sense of
  `Digraph.IsAcyclic`.

## Implementation notes

The proof is by strong induction on a vertex finset `t`, with the weights `P` computed inside `t`:
remove a vertex `i₀` of `t` minimizing its weight together with its in-neighbours in `t`, whose
terms total at most `1`, and add `i₀` to the set found for the rest, which has no edge into `i₀`.
Inside the induction, acyclicity is kept in source form: every nonempty subset has a vertex that
no other vertex of the subset points to. This is turned into `Digraph.IsAcyclic` at the end
through `Digraph.isAcyclic_iff_wellFounded`.
-/

@[expose] public section

namespace Digraph

open Finset

variable {V : Type*} [DecidableEq V]

-- For `0 ≤ a ≤ b ≤ c`, `a / c ≤ a / b`; when `b = 0` both sides vanish.
private theorem div_le_div_of_le_of_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · have : a = 0 := le_antisymm (hb ▸ hab) ha
    simp [this]
  · exact div_le_div_of_nonneg_left ha hb hbc

-- The bound inside a vertex finset `t`, with the weights computed inside `t` and acyclicity in
-- source form.
private theorem exists_source_acyclic_subset (G : Digraph V) [DecidableRel G.Adj] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (t : Finset V) :
    ∃ A ⊆ t, (∀ T ⊆ A, T.Nonempty → ∃ i ∈ T, ∀ j ∈ T, j ≠ i → ¬ G.Adj j i) ∧
      ∑ i ∈ t, p i / (p i + ∑ j ∈ t.filter (fun j => j ≠ i ∧ G.Adj j i), p j) ≤ A.card := by
  induction t using Finset.strongInduction with
  | _ t ih =>
  set P : Finset V → V → ℝ := fun s i => p i + ∑ j ∈ s.filter (fun j => j ≠ i ∧ G.Adj j i), p j
    with hPdef
  have hP_ge : ∀ s i, p i ≤ P s i := fun s i => by
    simp only [hPdef]
    linarith [sum_nonneg fun j (_ : j ∈ s.filter (fun j => j ≠ i ∧ G.Adj j i)) => hp j]
  rcases t.eq_empty_or_nonempty with rfl | htne
  · refine ⟨∅, subset_refl _, fun T hT hne => ?_, by simp⟩
    rw [subset_empty.1 hT] at hne
    exact absurd hne not_nonempty_empty
  obtain ⟨i₀, hi₀, hmin⟩ := t.exists_min_image (P t) htne
  set F := t.filter (fun j => j ≠ i₀ ∧ G.Adj j i₀) with hF
  have hi₀F : i₀ ∉ F := fun h => (mem_filter.1 h).2.1 rfl
  set N := insert i₀ F with hN
  have hNt : N ⊆ t := insert_subset hi₀ (filter_subset _ _)
  have hi₀N : i₀ ∈ N := mem_insert_self _ _
  set t' := t \ N with ht'
  have ht't : t' ⊂ t := ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hi₀)).2 hi₀N⟩
  obtain ⟨A', hA't', hA'acyc, hA'sum⟩ := ih t' ht't
  have hi₀A' : i₀ ∉ A' := fun h => (mem_sdiff.1 (hA't' h)).2 hi₀N
  -- The terms outside `N` only grow when the weights are computed inside `t'`.
  have hrest : ∑ i ∈ t', p i / P t i ≤ ∑ i ∈ t', p i / P t' i := by
    refine sum_le_sum fun i _ => div_le_div_of_le_of_le (hp i) (hP_ge t' i) ?_
    have hsub : ∑ j ∈ t'.filter (fun j => j ≠ i ∧ G.Adj j i), p j ≤
        ∑ j ∈ t.filter (fun j => j ≠ i ∧ G.Adj j i), p j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset) fun j _ _ => hp j
    simp only [hPdef]
    linarith
  -- The terms of `N` total at most `1`.
  have hsumN : ∑ w ∈ N, p w = P t i₀ := by
    rw [hN, sum_insert hi₀F]
  have hhead : ∑ w ∈ N, p w / P t w ≤ 1 := by
    rcases (sum_nonneg fun w (_ : w ∈ N) => hp w).eq_or_lt with h0 | hpos
    · have hz : ∀ w ∈ N, p w = 0 := (sum_eq_zero_iff_of_nonneg fun w _ => hp w).1 h0.symm
      rw [sum_eq_zero fun w hw => by rw [hz w hw, zero_div]]
      exact zero_le_one
    · rw [hsumN] at hpos
      calc ∑ w ∈ N, p w / P t w ≤ ∑ w ∈ N, p w / P t i₀ :=
            sum_le_sum fun w hw => div_le_div_of_nonneg_left (hp w) hpos (hmin w (hNt hw))
        _ = (∑ w ∈ N, p w) / P t i₀ := by rw [sum_div]
        _ = 1 := by rw [hsumN, div_self hpos.ne']
  refine ⟨insert i₀ A', insert_subset hi₀ (hA't'.trans sdiff_subset), fun T hT hne => ?_, ?_⟩
  · by_cases hT0 : i₀ ∈ T
    · -- No vertex of `A'` has an edge into `i₀`.
      refine ⟨i₀, hT0, fun j hj hji hadj => ?_⟩
      have hjA' : j ∈ A' := (mem_insert.1 (hT hj)).resolve_left hji
      have hjt' := hA't' hjA'
      exact (mem_sdiff.1 hjt').2
        (mem_insert_of_mem (mem_filter.2 ⟨(mem_sdiff.1 hjt').1, hji, hadj⟩))
    · refine hA'acyc T (fun x hx => ?_) hne
      exact (mem_insert.1 (hT hx)).resolve_left fun h => hT0 (h ▸ hx)
  · have hsplit := sum_sdiff hNt (f := fun i => p i / P t i)
    rw [card_insert_of_notMem hi₀A', Nat.cast_add, Nat.cast_one]
    change ∑ i ∈ t, p i / P t i ≤ _
    linarith

/-- **A weighted Caro–Wei bound for directed graphs.** Let $G$ be a directed graph on a finite set
of vertices, possibly with loops, and let $p$ be nonnegative real weights on the vertices. For a
vertex $i$ let
$$P_i = p_i + \sum_j p_j,$$
the sum running over the vertices $j \ne i$ with an edge from $j$ to $i$. Then there is a set $A$
of vertices such that the edges of $G$ between distinct vertices of $A$ form an acyclic directed
graph, that is, no vertex of $A$ can be reached from itself by a directed walk of positive length
that stays in $A$ and uses no loop, and
$$\sum_i \frac{p_i}{P_i} \le |A|,$$
where a term with $P_i = 0$, and then $p_i = 0$, is read as $0$.

Source: derived here. -/
theorem exists_isAcyclic_sum_div_le_card [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∃ A : Finset V, (Digraph.mk fun j i => j ∈ A ∧ i ∈ A ∧ j ≠ i ∧ G.Adj j i).IsAcyclic ∧
      ∑ i, p i / (p i + ∑ j ∈ univ.filter (fun j => j ≠ i ∧ G.Adj j i), p j) ≤ A.card := by
  obtain ⟨A, -, hacyc, hsum⟩ := exists_source_acyclic_subset G hp univ
  refine ⟨A, ?_, hsum⟩
  rw [isAcyclic_iff_wellFounded, WellFounded.wellFounded_iff_has_min]
  intro s hs
  classical
  by_cases hsA : ∃ x ∈ s, x ∈ A
  · obtain ⟨i, hi, hsrc⟩ := hacyc (A.filter (· ∈ s)) (filter_subset _ _)
      (let ⟨x, hxs, hxA⟩ := hsA; ⟨x, mem_filter.2 ⟨hxA, hxs⟩⟩)
    refine ⟨i, (mem_filter.1 hi).2, fun x hxs hadj => ?_⟩
    exact hsrc x (mem_filter.2 ⟨hadj.1, hxs⟩) hadj.2.2.1 hadj.2.2.2
  · obtain ⟨m, hm⟩ := hs
    exact ⟨m, hm, fun x _ hadj => hsA ⟨m, hm, hadj.2.1⟩⟩

end Digraph

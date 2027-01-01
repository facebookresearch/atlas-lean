/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

/-!
# A weighted Caro–Wei bound

Let `G` be a finite simple graph and `p` nonnegative weights on its vertices. For a vertex `v`,
`p v + ∑ u ∈ G.neighborFinset v, p u` is the weight of its closed neighbourhood. The sum over the
vertices of `p v` divided by the weight of its closed neighbourhood is at most the size of some
independent set, hence at most the independence number. With equal weights this is the Caro–Wei
bound `∑ v, 1 / (G.degree v + 1) ≤ G.indepNum` (`SimpleGraph.caroWei_le_indepNum`).

## Main results

* `SimpleGraph.weightedCaroWei_le_indepNum`: the independent set and the bound by the independence
  number.

## Implementation notes

The proof is an induction over a set `t` of vertices, with the weights of the closed
neighbourhoods taken in the whole graph. A vertex `v` of `t` whose closed neighbourhood has the
least weight is put in the independent set, and `v` and its neighbours are removed from `t`. The
removed terms total at most `1`: each has a denominator at least that of `v`, and their numerators
add up to at most the weight of the closed neighbourhood of `v`. With Lean's convention `x / 0 = 0`
a term with a vanishing denominator is `0`, and then its numerator vanishes as well.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

-- The bound over a set `t` of vertices, with the closed-neighbourhood weights of the whole graph.
private theorem weightedCaroWei_aux {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (t : Finset V) :
    ∃ s ⊆ t, G.IsIndepSet (s : Set V) ∧
      ∑ v ∈ t, p v / (p v + ∑ u ∈ G.neighborFinset v, p u) ≤ s.card := by
  classical
  set Q : V → ℝ := fun v ↦ p v + ∑ u ∈ G.neighborFinset v, p u with hQ
  have hQ0 : ∀ v, 0 ≤ Q v := fun v ↦ add_nonneg (hp v) (Finset.sum_nonneg fun u _ ↦ hp u)
  change ∃ s ⊆ t, G.IsIndepSet (s : Set V) ∧ ∑ v ∈ t, p v / Q v ≤ s.card
  induction t using Finset.strongInduction with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image t Q htne
    set NV : Finset V := insert v (t.filter (G.Adj v)) with hNV
    have hNVsub : NV ⊆ t := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact (Finset.mem_filter.mp hx).1
    have hvNV : v ∈ NV := Finset.mem_insert_self _ _
    have hlt : t \ NV ⊂ t := Finset.sdiff_ssubset hNVsub ⟨v, hvNV⟩
    obtain ⟨S', hS'sub, hS'ind, hS'card⟩ := ih (t \ NV) hlt
    have hvS' : v ∉ S' := fun h ↦ (Finset.mem_sdiff.mp (hS'sub h)).2 hvNV
    have hnadj : ∀ u ∈ S', ¬ G.Adj v u := fun u hu hadj ↦
      (Finset.mem_sdiff.mp (hS'sub hu)).2 (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hS'sub hu)).1, hadj⟩))
    refine ⟨insert v S', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact (Finset.mem_sdiff.mp (hS'sub hx)).1
    · intro a ha b hb hab hadj
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact hab rfl
        · exact hnadj b hb hadj
      · rcases hb with rfl | hb
        · exact hnadj a ha (G.adj_symm hadj)
        · exact hS'ind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hadj
    · -- The removed terms total at most `1`.
      have hnum : ∑ u ∈ NV, p u ≤ Q v := by
        rw [hNV, Finset.sum_insert (fun h ↦ G.irrefl (Finset.mem_filter.mp h).2)]
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ hp u)
        intro x hx
        exact (G.mem_neighborFinset v x).mpr (Finset.mem_filter.mp hx).2
      have hhead : ∑ u ∈ NV, p u / Q u ≤ 1 := by
        rcases (hQ0 v).eq_or_lt with h0 | hpos
        · -- Every weight in the closed neighbourhood of `v` vanishes.
          have hzero : ∀ u ∈ NV, p u = 0 := fun u hu ↦
            le_antisymm ((Finset.single_le_sum (fun w _ ↦ hp w) hu).trans (h0 ▸ hnum)) (hp u)
          rw [Finset.sum_eq_zero fun u hu ↦ by rw [hzero u hu, zero_div]]
          exact zero_le_one
        · calc ∑ u ∈ NV, p u / Q u ≤ ∑ u ∈ NV, p u / Q v :=
                Finset.sum_le_sum fun u hu ↦
                  div_le_div_of_nonneg_left (hp u) hpos (hmin u (hNVsub hu))
            _ = (∑ u ∈ NV, p u) / Q v := (Finset.sum_div _ _ _).symm
            _ ≤ 1 := (div_le_one hpos).mpr hnum
      have hsplit := Finset.sum_sdiff hNVsub (f := fun u ↦ p u / Q u)
      rw [Finset.card_insert_of_notMem hvS', Nat.cast_add, Nat.cast_one]
      linarith

/-- **Weighted Caro–Wei bound.** Let $G$ be a finite simple graph and let $p$ assign a weight
$p(v) \ge 0$ to every vertex $v$. For a vertex $v$, let
$$p(N[v]) = p(v) + \sum_{u \sim v} p(u)$$
be the weight of its closed neighbourhood $N[v]$, made of $v$ and its neighbours. Then there is an
independent set $S$ of $G$ with
$$\sum_v \frac{p(v)}{p(N[v])} \le |S|.$$
In particular the sum is at most the independence number $\alpha(G)$. A term whose denominator
$p(N[v])$ is zero is read as $0$; its numerator $p(v)$ is then zero as well.

Source: derived here. -/
theorem weightedCaroWei_le_indepNum {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    (∃ s : Finset V, G.IsIndepSet (s : Set V) ∧
      ∑ v, p v / (p v + ∑ u ∈ G.neighborFinset v, p u) ≤ s.card) ∧
      ∑ v, p v / (p v + ∑ u ∈ G.neighborFinset v, p u) ≤ G.indepNum := by
  obtain ⟨s, -, hs, hsum⟩ := weightedCaroWei_aux (G := G) hp Finset.univ
  refine ⟨⟨s, hs, hsum⟩, hsum.trans ?_⟩
  exact_mod_cast hs.card_le_indepNum

end SimpleGraph

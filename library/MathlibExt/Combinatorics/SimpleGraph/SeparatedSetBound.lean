/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Separated sets in connected graphs of large minimum degree

Let `G` be a finite connected graph on `n` vertices with minimum degree at least `δ`, and let
`r ≥ 1`. If the vertices of `A` are pairwise at distance more than `2r`, and every vertex of `A`
has some vertex at distance at least `r`, then `#A * r * (δ + 1) ≤ 3n`.

The balls of radius `r` around the vertices of `A` are pairwise disjoint. Each ball contains
`⌈r / 3⌉` disjoint closed neighbourhoods of vertices on a shortest path leaving its centre, so it
has at least `⌈r / 3⌉ * (δ + 1)` vertices.

## Main results

* `SimpleGraph.Connected.card_mul_le_of_two_mul_lt_dist`: the counting bound.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a finite connected graph with minimum degree at least `δ`, a set `A` of vertices that are
pairwise at distance more than `2 * r` (with `1 ≤ r`), each having some vertex at distance at least
`r`, satisfies `#A * (r * (δ + 1)) ≤ 3 * Fintype.card V`. -/
theorem Connected.card_mul_le_of_two_mul_lt_dist (hconn : G.Connected) {δ : ℕ}
    (hminDeg : ∀ v : V, δ ≤ G.degree v) {r : ℕ} (hr : 1 ≤ r) (A : Finset V)
    (hsep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → 2 * r < G.dist a₁ a₂)
    (hecc : ∀ a ∈ A, ∃ w : V, r ≤ G.dist a w) :
    #A * (r * (δ + 1)) ≤ 3 * Fintype.card V := by
  classical
  set n := Fintype.card V
  set ball := fun (a : V) => Finset.univ.filter (fun w => G.dist a w ≤ r) with ball_def
  have hdisjoint : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (ball a₁) (ball a₂) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [ball_def, mem_filter, mem_univ, true_and] at hx₁ hx₂
    have htri : G.dist a₁ a₂ ≤ G.dist a₁ x + G.dist x a₂ := hconn.dist_triangle
    have hcomm : G.dist x a₂ = G.dist a₂ x := SimpleGraph.dist_comm
    have hsep' := hsep a₁ ha₁ a₂ ha₂ hne
    omega
  -- Take centres at multiples of three up to r - 1, leaving room for their neighbours.
  let k := (r - 1) / 3 + 1
  have h3j_le_r {j : ℕ} (hj : j ∈ range k) : 3 * j + 1 ≤ r := by
    rw [mem_range] at hj
    omega
  have hball_size : ∀ a ∈ A, k * (δ + 1) ≤ (ball a).card := by
    intro a ha
    obtain ⟨w, hw⟩ := hecc a ha
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a w
    let shell (j : ℕ) := univ.filter fun x => 3 * j - 1 ≤ G.dist a x ∧ G.dist a x ≤ 3 * j + 1
    have hshell_sub : (range k).biUnion shell ⊆ ball a := by
      refine biUnion_subset.mpr ?_
      intro j hj x hx
      simp only [shell, ball_def, mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.2.trans (h3j_le_r hj)
    have hshell_card : ∀ j ∈ range k, δ + 1 ≤ (shell j).card := by
      intro j hj
      let u := p.getVert (3 * j)
      have hu_dist : G.dist a u = 3 * j := by
        have hlen : 3 * j ≤ p.length := by
          have := h3j_le_r hj
          omega
        simpa only [Walk.take_length, inf_eq_left.mpr hlen] using
          (length_eq_dist_of_subwalk hp (p.isSubwalk_take (3 * j))).symm
      have hsub : insert u (G.neighborFinset u) ⊆ shell j := by
        intro x hx
        simp only [shell, mem_filter, mem_univ, true_and]
        simp only [mem_insert, mem_neighborFinset] at hx
        rcases hx with rfl | hadj
        · omega
        · have := hadj.diff_dist_adj (u := a)
          omega
      refine le_trans ?_ (card_le_card hsub)
      rw [card_insert_of_notMem (G.notMem_neighborFinset_self u), card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ (hminDeg u)
    have hshell_disj : (range k : Set ℕ).PairwiseDisjoint shell := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      simp only [shell, mem_filter, mem_univ, true_and] at hxi hxj
      omega
    calc
      k * (δ + 1) = #(range k) * (δ + 1) := by rw [card_range]
      _ ≤ ∑ j ∈ range k, #(shell j) := card_nsmul_le_sum _ _ _ hshell_card
      _ = #((range k).biUnion shell) := (card_biUnion hshell_disj).symm
      _ ≤ #(ball a) := card_le_card hshell_sub
  have hintermediate : A.card * (k * (δ + 1)) ≤ n := by
    calc
      _ ≤ ∑ a ∈ A, #(ball a) := card_nsmul_le_sum _ _ _ hball_size
      _ = #(A.biUnion ball) := (card_biUnion hdisjoint).symm
      _ ≤ n := card_le_univ _
  calc A.card * (r * (δ + 1))
      ≤ A.card * (k * 3 * (δ + 1)) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; omega
    _ = 3 * (A.card * (k * (δ + 1))) := by ring
    _ ≤ 3 * n := Nat.mul_le_mul_left 3 hintermediate

end SimpleGraph

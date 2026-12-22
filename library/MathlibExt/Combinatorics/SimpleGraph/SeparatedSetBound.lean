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
  set n := Fintype.card V with hn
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
  have hball_size : ∀ a ∈ A, (r + 2) / 3 * (δ + 1) ≤ (ball a).card := by
    intro a ha
    obtain ⟨w, hw⟩ := hecc a ha
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a w
    have hp_len : r ≤ p.length := by omega
    have hdist_getVert : ∀ i : ℕ, i ≤ p.length → G.dist a (p.getVert i) = i := by
      intro i hi
      have h_upper : G.dist a (p.getVert i) ≤ i := by
        have h := SimpleGraph.dist_le (p.take i)
        rw [Walk.take_length, min_eq_left hi] at h
        exact h
      have h_lower : i ≤ G.dist a (p.getVert i) := by
        have htri : G.dist a w ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) w := hconn.dist_triangle
        have hdrop := SimpleGraph.dist_le (p.drop i)
        rw [Walk.drop_length] at hdrop
        omega
      omega
    set k := (r + 2) / 3
    have hk_pos : 0 < k := by omega
    let shell : Fin k → Finset V := fun ⟨j, hj⟩ =>
      if j = 0 then Finset.univ.filter (fun x => G.dist a x ≤ 1)
      else Finset.univ.filter (fun x => 3 * j - 1 ≤ G.dist a x ∧ G.dist a x ≤ 3 * j + 1)
    have h3j_le_r : ∀ j : ℕ, j < k → 3 * j + 1 ≤ r := by
      intro j hj
      have h1 : 3 * k ≤ r + 2 := by
        have := Nat.div_mul_le_self (r + 2) 3; omega
      omega
    have hshell_sub : ∀ j : Fin k, shell j ⊆ ball a := by
      intro ⟨j, hj⟩
      simp only [shell, ball_def]
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      by_cases hj0 : j = 0
      · simp [hj0] at hx; linarith [h3j_le_r 0 (by omega : 0 < k)]
      · simp [hj0] at hx; linarith [h3j_le_r j hj]
    have hshell_card : ∀ j : Fin k, δ + 1 ≤ (shell j).card := by
      intro ⟨j, hj⟩
      by_cases hj0 : j = 0
      · simp only [shell, hj0, ite_true]
        have hsub : insert a (G.neighborFinset a) ⊆ Finset.univ.filter (fun x => G.dist a x ≤ 1) := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and]
          simp only [mem_insert, mem_neighborFinset] at hx
          cases hx with
          | inl h => subst h; simp [SimpleGraph.dist_self]
          | inr h => rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
        have hcard : (insert a (G.neighborFinset a)).card = G.degree a + 1 := by
          rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self G a)]
          simp [SimpleGraph.card_neighborFinset_eq_degree]
        linarith [card_le_card hsub, hminDeg a]
      · simp only [shell, hj0, ite_false]
        have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        have h3j_le : 3 * j ≤ p.length := by
          have := h3j_le_r j hj; omega
        set u := p.getVert (3 * j)
        have hu_dist : G.dist a u = 3 * j := hdist_getVert (3 * j) h3j_le
        have hsub : insert u (G.neighborFinset u) ⊆
            Finset.univ.filter (fun x => 3 * j - 1 ≤ G.dist a x ∧ G.dist a x ≤ 3 * j + 1) := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and]
          simp only [mem_insert, mem_neighborFinset] at hx
          cases hx with
          | inl h => subst h; rw [hu_dist]; omega
          | inr h =>
            constructor
            · have htri : G.dist a u ≤ G.dist a x + G.dist x u := hconn.dist_triangle
              have hdist_xu : G.dist x u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
              omega
            · have htri : G.dist a x ≤ G.dist a u + G.dist u x := hconn.dist_triangle
              have hdist_ux : G.dist u x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
              omega
        have hcard : (insert u (G.neighborFinset u)).card = G.degree u + 1 := by
          rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self G u)]
          simp [SimpleGraph.card_neighborFinset_eq_degree]
        linarith [card_le_card hsub, hminDeg u]
    have hshell_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (shell i₁) (shell i₂) := by
      intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [shell] at hx₁ hx₂
      simp only [Fin.mk.injEq, ne_eq] at hne
      by_cases hj₁0 : j₁ = 0
      · simp [hj₁0] at hx₁
        have hj₂0 : j₂ ≠ 0 := by omega
        simp [hj₂0] at hx₂
        omega
      · by_cases hj₂0 : j₂ = 0
        · simp [hj₂0] at hx₂
          simp [hj₁0] at hx₁
          omega
        · simp [hj₁0] at hx₁
          simp [hj₂0] at hx₂
          omega
    have hk_bound : k * (δ + 1) ≤ (ball a).card := by
      calc k * (δ + 1)
          = (Finset.univ : Finset (Fin k)).card * (δ + 1) := by simp
        _ = (Finset.univ : Finset (Fin k)).sum (fun _ => δ + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.univ : Finset (Fin k)).sum (fun j => (shell j).card) := by
            apply Finset.sum_le_sum; intro j _; exact hshell_card j
        _ = ((Finset.univ : Finset (Fin k)).biUnion shell).card := by
            rw [Finset.card_biUnion]; intro i _ j _ hij; exact hshell_disj i j hij
        _ ≤ (ball a).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
            obtain ⟨j, hxj⟩ := hx
            exact hshell_sub j hxj
    exact hk_bound
  have hsum_le_n : A.sum (fun a => (ball a).card) ≤ n := by
    calc A.sum (fun a => (ball a).card)
        = (A.biUnion ball).card := by
          rw [Finset.card_biUnion hdisjoint]
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by rw [Finset.card_univ, hn]
  have hintermediate : A.card * ((r + 2) / 3 * (δ + 1)) ≤ n := by
    calc A.card * ((r + 2) / 3 * (δ + 1))
        = A.sum (fun _ => (r + 2) / 3 * (δ + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ A.sum (fun a => (ball a).card) := by
          apply Finset.sum_le_sum; intro a ha; exact hball_size a ha
      _ ≤ n := hsum_le_n
  calc A.card * (r * (δ + 1))
      ≤ A.card * ((r + 2) / 3 * 3 * (δ + 1)) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; omega
    _ = 3 * (A.card * ((r + 2) / 3 * (δ + 1))) := by ring
    _ ≤ 3 * n := by linarith

end SimpleGraph

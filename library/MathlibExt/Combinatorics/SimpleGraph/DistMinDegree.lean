/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Distances in connected graphs of large minimum degree

In a finite connected graph on `n` vertices with minimum degree at least `δ`, every two vertices
`u`, `v` satisfy `dist u v * (δ + 1) ≤ 3 * n`, so the diameter is at most `3n / (δ + 1)`
(Erdős–Pach–Pollack–Tuza).

On a shortest `u`–`v` path the closed neighbourhoods of the vertices at positions `0, 3, 6, …` are
pairwise disjoint and each has at least `δ + 1` vertices.

## Main results

* `SimpleGraph.Connected.dist_mul_succ_le`: the distance bound.
-/

@[expose] public section

namespace SimpleGraph

open Walk Finset

private lemma dist_getVert_eq {V : Type*}
    {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hji : j - i ≤ p.length - i := Nat.sub_le_sub_right hj i
  have hend : (p.drop i).getVert (j - i) = p.getVert j := by
    simp [Nat.add_sub_cancel' hij]
  apply le_antisymm
  · let w : G.Walk (p.getVert i) (p.getVert j) :=
      ((p.drop i).take (j - i)).copy rfl hend
    calc G.dist (p.getVert i) (p.getVert j)
        ≤ w.length := dist_le w
      _ = j - i := by simp [w, length_copy, take_length, drop_length, Nat.min_eq_left hji]
  · by_contra hlt
    simp only [not_le] at hlt
    have hreach : G.Reachable (p.getVert i) (p.getVert j) :=
      ⟨((p.drop i).take (j - i)).copy rfl hend⟩
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    let tail : G.Walk (p.getVert j) v := (p.drop j).copy rfl rfl
    let w' : G.Walk u v := ((p.take i).append q).append tail
    have hw'len : w'.length = i + q.length + (p.length - j) := by
      simp [w', tail, length_append, take_length, drop_length,
            Nat.min_eq_left (le_trans hij hj)]
    exact absurd (show w'.length < p.length by omega) (Nat.not_lt.mpr (hp ▸ dist_le w'))

/-- In a finite connected graph with minimum degree at least `δ > 0`, every two vertices satisfy
`G.dist u v * (δ + 1) ≤ 3 * Fintype.card V`. -/
theorem Connected.dist_mul_succ_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {δ : ℕ} (hδ_pos : 0 < δ)
    (hmin : ∀ v : V, δ ≤ G.degree v) (u v : V) :
    G.dist u v * (δ + 1) ≤ 3 * Fintype.card V := by
  classical
  set d := G.dist u v with hd_def
  set n := Fintype.card V
  suffices h : (d / 3 + 1) * (δ + 1) ≤ n by
    have hmod := Nat.div_add_mod d 3
    have hlt := Nat.mod_lt d (show 0 < 3 by omega)
    nlinarith [Nat.mul_le_mul_right (δ + 1) (show d / 3 * 3 ≤ d from Nat.div_mul_le_self d 3)]
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hdiv : 3 * (d / 3) ≤ d := by omega
  let N : ℕ → Finset V := fun k =>
    insert (p.getVert (3 * k)) (G.neighborFinset (p.getVert (3 * k)))
  let S := range (d / 3 + 1)
  have hNcard : ∀ k ∈ S, δ + 1 ≤ (N k).card := by
    intro k _
    simp only [N]
    rw [card_insert_of_notMem ((G.mem_neighborFinset _ _).not.mpr (G.loopless.irrefl _)),
        card_neighborFinset_eq_degree]
    linarith [hmin (p.getVert (3 * k))]
  have hpwd : (S : Set ℕ).PairwiseDisjoint N := by
    intro a ha b hb hab
    have ha' : a < d / 3 + 1 := by simpa [S] using ha
    have hb' : b < d / 3 + 1 := by simpa [S] using hb
    change Disjoint (N a) (N b)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N, mem_insert, mem_neighborFinset] at hw1 hw2
    have hda : G.dist (p.getVert (3 * a)) w ≤ 1 := by
      rcases hw1 with rfl | hadj
      · simp
      · exact le_of_eq (dist_eq_one_iff_adj.mpr hadj)
    have hdb : G.dist w (p.getVert (3 * b)) ≤ 1 := by
      rcases hw2 with rfl | hadj
      · simp
      · rw [dist_comm]; exact le_of_eq (dist_eq_one_iff_adj.mpr hadj)
    have htri : G.dist (p.getVert (3 * a)) (p.getVert (3 * b)) ≤ 2 :=
      le_trans (hconn.dist_triangle) (by linarith)
    rcases Nat.lt_or_gt_of_ne hab with hab_lt | hab_lt
    · have h3b : 3 * b ≤ p.length := by linarith [hp_len]
      have := dist_getVert_eq hp_len (show 3 * a ≤ 3 * b by omega) h3b
      omega
    · have h3a : 3 * a ≤ p.length := by linarith [hp_len]
      have := dist_getVert_eq hp_len (show 3 * b ≤ 3 * a by omega) h3a
      rw [dist_comm] at htri
      omega
  have h1 : S.card * (δ + 1) ≤ ∑ k ∈ S, (N k).card :=
    Finset.card_nsmul_le_sum S (fun k => (N k).card) (δ + 1) hNcard
  have h2 : ∑ k ∈ S, (N k).card = (S.biUnion N).card :=
    (Finset.card_biUnion hpwd).symm
  have h3 : (S.biUnion N).card ≤ n := Finset.card_le_univ _
  simp only [S, card_range] at h1
  linarith

end SimpleGraph

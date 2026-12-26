/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DegeneracyColoring
public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GreedyEmbedding
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometrically bounded layers of a degenerate graph

Each induced subgraph has average degree at most twice the degeneracy. Removing all
vertices with at most eight times the degeneracy neighbours leaves at most a quarter.
Colouring breaks each removed layer into independent batches.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

variable {V : Type*} {H : SimpleGraph V} {d T : ℕ}

/-- Orienting towards later vertices of `SimpleGraph.IsDegenerate.exists_degeneracyOrdering`
bounds the sum of degrees inside any vertex set. -/
private lemma total_degree [Finite V] [DecidableRel H.Adj] (h : H.IsDegenerate d) (S : Finset V) :
    ∑ v ∈ S, (S.filter (H.Adj v)).card ≤ 2 * d * S.card := by
  obtain ⟨e, he, bound⟩ := h.exists_degeneracyOrdering
  let w (v u : V) : ℕ := if H.Adj v u ∧ e v < e u then 1 else 0
  have fwd : ∑ v ∈ S, ∑ u ∈ S, w v u ≤ S.card * d := by
    refine le_trans (sum_le_card_nsmul S _ d ?_) (by simp)
    intro v _
    let A := S.filter fun u => H.Adj v u ∧ e v < e u
    have hsub : (A : Set V) ⊆ H.neighborSet v ∩ {u | e v < e u} :=
      fun _ hu => (mem_filter.mp hu).2
    rw [show (∑ u ∈ S, w v u) = A.card from (card_filter _ _).symm, ← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub).trans (bound v)
  have eq (v u : V) : (if H.Adj v u then 1 else 0) = w v u + w u v := by
    by_cases ha : H.Adj v u
    · rcases lt_or_gt_of_ne (he.ne ha.ne) with hl | hl
      · simp [w, ha, ha.symm, hl, hl.not_gt]
      · simp [w, ha, ha.symm, hl, hl.not_gt]
    · simp [w, ha, mt _root_.SimpleGraph.Adj.symm ha]
  calc
    _ = ∑ v ∈ S, ∑ u ∈ S, (w v u + w u v) := by simp_rw [card_filter, eq]
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [show (∑ v ∈ S, ∑ u ∈ S, w u v) = ∑ u ∈ S, ∑ v ∈ S, w u v from sum_comm]
      nlinarith

private lemma shrink [Finite V] [DecidableRel H.Adj] (hd : 1 ≤ d) (h : H.IsDegenerate d)
    (S : Finset V) (hn : S.card ≤ 4 ^ (T + 1)) :
    (S.filter fun v => 8 * d < (S.filter (H.Adj v)).card).card ≤ 4 ^ T := by
  let B := S.filter fun v => 8 * d < (S.filter (H.Adj v)).card
  have hb : B.card * (8 * d) ≤ 2 * d * S.card := by
    calc
      _ = ∑ _v ∈ B, 8 * d := by simp
      _ ≤ ∑ v ∈ B, (S.filter (H.Adj v)).card :=
        sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v ∈ S, (S.filter (H.Adj v)).card := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := total_degree h S
  rw [pow_succ] at hn
  apply (Nat.le_of_mul_le_mul_right _ (show 0 < 8 * d by omega))
  change B.card * _ ≤ _
  nlinarith [Nat.mul_le_mul_left (2 * d) hn]

private lemma peel [Finite V] [DecidableRel H.Adj] (hd : 1 ≤ d) (h : H.IsDegenerate d)
    (S : Finset V) (hn : S.card ≤ 4 ^ T) :
    ∃ l : V → ℕ, (∀ v ∈ S, l v ≤ T) ∧ (∀ i, (S.filter fun v => l v = i).card ≤ 4 ^ i) ∧
      ∀ v ∈ S, (S.filter fun u => H.Adj v u ∧ l u ≤ l v).card ≤ 8 * d := by
  classical
  induction T generalizing S with
  | zero =>
    rw [pow_zero] at hn
    refine ⟨fun _ => 0, fun _ _ => le_rfl, fun i => ?_, fun v _ => ?_⟩
    · exact (card_filter_le _ _).trans (hn.trans (Nat.one_le_pow _ _ (by decide)))
    · exact (card_filter_le _ _).trans (by omega)
  | succ T ih =>
    let B := S.filter fun v => 8 * d < (S.filter (H.Adj v)).card
    obtain ⟨l, hl, size, deg⟩ := ih B (shrink hd h S hn)
    let m := fun v => if v ∈ B then l v else T + 1
    refine ⟨m, fun v _ => ?_, fun i => ?_, fun v hv => ?_⟩
    · unfold m
      split
      · exact Nat.le_succ_of_le (hl v ‹_›)
      · exact le_rfl
    · by_cases hi : T + 1 = i
      · subst i
        exact (card_filter_le _ _).trans hn
      apply le_trans _ (size i)
      apply card_le_card
      intro v hv
      have h' := (mem_filter.mp hv).2
      unfold m at h'
      split at h'
      · exact mem_filter.mpr ⟨‹_›, h'⟩
      · contradiction
    · by_cases hv' : v ∈ B
      · apply le_trans _ (deg v hv')
        apply card_le_card
        intro u hu
        obtain ⟨_, hadj, le⟩ := mem_filter.mp hu
        have hu' : u ∈ B := by
          by_contra hu'
          simp [m, hv', hu'] at le
          exact le.not_ge (hl v hv')
        exact mem_filter.mpr ⟨hu', hadj, by simpa [m, hv', hu'] using le⟩
      have small : (S.filter (H.Adj v)).card ≤ 8 * d :=
        le_of_not_gt fun h' => hv' (mem_filter.mpr ⟨hv, h'⟩)
      exact (card_le_card (fun u hu => mem_filter.mpr
        ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.1⟩)).trans small

/-- For a `d`-degenerate graph with `d ≥ 1` and at most `4 ^ T` vertices, there
are layers `0,…,T` of size at most `4 ^ i` in layer `i` and a proper colouring with
`d + 1` colours. In lexicographic order of layer and colour every vertex has at
most `8 * d` earlier neighbours. Uses `SimpleGraph.IsDegenerate.colorable`. -/
theorem layers [Fintype V] (hd : 1 ≤ d) (h : H.IsDegenerate d) (hn : Fintype.card V ≤ 4 ^ T) :
    ∃ (l : V → Fin (T + 1)) (a : V → Fin (d + 1)),
      (∀ i, (univ.filter fun v => l v = i).card ≤ 4 ^ i.val) ∧
      (∀ v u, H.Adj v u → a v ≠ a u) ∧
      ∀ v, (earlier H (fun u => toLex (l u, a u)) v).card ≤ 8 * d := by
  classical
  obtain ⟨k, hk, size, deg⟩ := peel hd h univ (card_univ.trans_le hn)
  obtain ⟨a⟩ := h.colorable
  let l (v) : Fin (T + 1) := ⟨k v, Nat.lt_succ_of_le (hk v (mem_univ _))⟩
  refine ⟨l, a, fun i => ?_, fun _ _ he => a.valid he, fun v => ?_⟩
  · exact (card_le_card (fun u hu => mem_filter.mpr
      ⟨mem_univ u, congrArg Fin.val (mem_filter.mp hu).2⟩)).trans (size i.val)
  · refine le_trans (card_le_card ?_) (deg v (mem_univ _))
    intro u hu
    obtain ⟨e, lt⟩ := mem_earlier.mp hu
    exact mem_filter.mpr ⟨mem_univ _, e, Prod.Lex.monotone_fst _ _ lt.le⟩

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

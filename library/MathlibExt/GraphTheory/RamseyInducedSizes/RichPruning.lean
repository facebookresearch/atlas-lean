/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.Incidences
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Pruning witnesses to failure of richness

Richness is recorded with reciprocal integer thresholds and an explicit bound on exceptions.
A witness to its failure produces a batch and a disjoint reservoir with sparse incidences to
that batch in the graph or its complement.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Vertices in `U` with fewer than `W.card / q` related elements in `W`, expressed without
division by the strict inequality `q * count < W.card`. -/
@[expose] public def thinVertices {V : Type*} (r : V → V → Prop) [DecidableRel r]
    (U W : Finset V) (q : ℕ) : Finset V := U.filter fun v => q * (W.filter (r v)).card < W.card

/-- Every `W ⊆ U` with `U.card ≤ d * W.card` has at most `b` exceptional vertices in `U`. A
vertex is exceptional if `q` times its neighbour count or its non-neighbour count in `W` is
less than `W.card`; non-neighbours include the vertex itself if it lies in `W`. -/
@[expose] public def RichOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (d q b : ℕ) : Prop :=
  ∀ W ⊆ U, U.card ≤ d * W.card →
    (thinVertices G.Adj U W q ∪ thinVertices (fun v w => ¬G.Adj v w) U W q).card ≤ b

private theorem prune {V : Type*} (r : V → V → Prop) [DecidableRel r]
    (hs : ∀ ⦃a b⦄, r a b → r b a) (U W : Finset V) {q m : ℕ} (hm : 0 < m)
    (hsize : 2 * m ≤ W.card) (hbad : m ≤ (thinVertices r U W (4 * q)).card) :
    ∃ S ⊆ U, ∃ T ⊆ W, S.card = m ∧ Disjoint S T ∧ W.card ≤ 4 * T.card ∧
      ∀ v ∈ T, q * (S.filter (r v)).card ≤ m := by
  classical
  obtain ⟨S, hS, hSm⟩ := exists_subset_card_eq hbad
  let heavy v := m < q * (S.filter (r v)).card
  let B := W.filter heavy
  let T := (W \ B) \ S
  have hlo : 4 * q * entries r S W ≤ m * W.card := by
    rw [entries_eq_sum, mul_sum, ← hSm]
    calc
      _ ≤ ∑ _v ∈ S, W.card := sum_le_sum fun v hv => (mem_filter.mp (hS hv)).2.le
      _ = _ := by simp
  have hhi : B.card * m ≤ q * entries r W S := by
    rw [entries_eq_sum, mul_sum]
    calc
      _ = ∑ _v ∈ B, m := by simp
      _ ≤ ∑ v ∈ B, q * (S.filter (r v)).card := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [entries_swap r hs W S] at hhi
  have hB : 4 * B.card ≤ W.card := by
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith only [hhi, hlo]
  refine ⟨S, hS.trans (filter_subset _ _), T, sdiff_subset.trans sdiff_subset, hSm,
    disjoint_sdiff_self_right, ?_, ?_⟩
  · have hrem := card_sdiff_add_card_eq_card (show B ⊆ W from filter_subset _ _)
    have hrem' := le_card_sdiff S (W \ B)
    dsimp only [T]
    omega
  · intro v hv
    obtain ⟨hvW, hvB⟩ := mem_sdiff.mp (mem_sdiff.mp hv).1
    exact le_of_not_gt (fun h => hvB (mem_filter.mpr ⟨hvW, h⟩))

/-- If richness at denominators `d,4q` fails with exception budget `2m`, `m > 0`, and the
reservoir `U` contains at least `2 d m` vertices, then it contains a batch of `m` vertices and
a disjoint reservoir `T` with `U.card ≤ 4 d * T.card`. Every vertex of `T` has at most `m / q`
neighbours in the batch, either in `G` for all vertices or in `Gᶜ` for all vertices. -/
public theorem batch_of_not_rich {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {d q m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hbig : d * (2 * m) ≤ U.card) (hnot : ¬RichOn G U d (4 * q) (2 * m)) :
    ∃ S ⊆ U, ∃ T ⊆ U, S.card = m ∧ Disjoint S T ∧ U.card ≤ 4 * d * T.card ∧
      ((∀ v ∈ T, q * (S.filter (G.Adj v)).card ≤ m) ∨
        (∀ v ∈ T, q * (S.filter (Gᶜ.Adj v)).card ≤ m)) := by
  unfold RichOn at hnot
  push Not at hnot
  obtain ⟨W, hWU, hW, hbad⟩ := hnot
  have hsize : 2 * m ≤ W.card := Nat.le_of_mul_le_mul_left (hbig.trans hW) hd
  have hscale {T : Finset V} (ht : W.card ≤ 4 * T.card) : U.card ≤ 4 * d * T.card :=
    hW.trans (by simpa only [mul_left_comm, mul_assoc] using Nat.mul_le_mul_left d ht)
  have hu := card_union_le (thinVertices G.Adj U W (4 * q))
    (thinVertices (fun v w => ¬G.Adj v w) U W (4 * q))
  by_cases hp : m ≤ (thinVertices G.Adj U W (4 * q)).card
  · obtain ⟨S, hS, T, hT, hc, hdis, ht, hv⟩ :=
      prune G.Adj (fun ⦃_ _⦄ h => G.adj_symm h) U W hm hsize hp
    exact ⟨S, hS, T, hT.trans hWU, hc, hdis, hscale ht, Or.inl hv⟩
  · have hn : m ≤ (thinVertices (fun v w => ¬G.Adj v w) U W (4 * q)).card := by omega
    have hsub : thinVertices (fun v w => ¬G.Adj v w) U W (4 * q) ⊆
        thinVertices Gᶜ.Adj U W (4 * q) := by
      intro v hv
      obtain ⟨hvU, hvn⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨hvU, lt_of_le_of_lt ?_ hvn⟩
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro w hw
      obtain ⟨hwW, hc⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hwW, hc.2⟩
    obtain ⟨S, hS, T, hT, hc, hdis, ht, hv⟩ := prune Gᶜ.Adj
      (fun ⦃_ _⦄ h => Gᶜ.adj_symm h) U W hm hsize (hn.trans (card_le_card hsub))
    exact ⟨S, hS, T, hT.trans hWU, hc, hdis, hscale ht, Or.inr hv⟩

end MathlibExt.GraphTheory.RamseyInducedSizes

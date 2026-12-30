/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RichPruning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite extraction of rich induced subgraphs

Repeated failures of richness accumulate batches with small cross-edge counts in the graph
or in its complement. The within-batch term in the density bound is kept separate throughout.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private structure Pile {V : Type*} (r : V → V → Prop) [DecidableRel r] (q m : ℕ)
    (A U : Finset V) : Prop where
  sep : Disjoint A U
  inner : q * entries r A A ≤ A.card ^ 2 + q * m * A.card
  outer : ∀ v ∈ U, q * (A.filter (r v)).card ≤ A.card

private theorem Pile.restrict {V : Type*} {r : V → V → Prop} [DecidableRel r] {q m : ℕ}
    {A U T : Finset V} (p : Pile r q m A U) (hTU : T ⊆ U) : Pile r q m A T :=
  ⟨p.sep.mono_right hTU, p.inner, fun v hv => p.outer v (hTU hv)⟩

private theorem Pile.extend {V : Type*} [DecidableEq V] {r : V → V → Prop} [DecidableRel r]
    {q m : ℕ} {A U S T : Finset V} (p : Pile r q m A U) (hs : ∀ ⦃a b⦄, r a b → r b a)
    (hSU : S ⊆ U) (hTU : T ⊆ U) (hSm : S.card = m) (hST : Disjoint S T)
    (hT : ∀ v ∈ T, q * (S.filter (r v)).card ≤ m) : Pile r q m (A ∪ S) T := by
  have hAS := p.sep.mono_right hSU
  refine ⟨disjoint_union_left.mpr ⟨p.sep.mono_right hTU, hST⟩,
    entries_adjoin_batch r hs A S hAS q m hSm p.inner (fun v hv => p.outer v (hSU hv)), ?_⟩
  intro v hv
  rw [filter_union, card_union_of_disjoint (hAS.mono (filter_subset _ _) (filter_subset _ _)),
    card_union_of_disjoint hAS, Nat.mul_add, hSm]
  exact Nat.add_le_add (p.outer v (hTU hv)) (hT v hv)

private theorem accumulate {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) {d q m K : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : d * (2 * m) ≤ K)
    (hfail : ∀ U ⊆ X, K ≤ U.card → ¬RichOn G U d (4 * q) (2 * m))
    (t : ℕ) (U A B : Finset V) (hUX : U ⊆ X) (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hU : (4 * d) ^ t * K ≤ U.card) (pa : Pile G.Adj q m A U) (pb : Pile Gᶜ.Adj q m B U) :
    ∃ Y ⊆ X, ∃ Z ⊆ X, A.card + B.card + t * m ≤ Y.card + Z.card ∧
      q * entries G.Adj Y Y ≤ Y.card ^ 2 + q * m * Y.card ∧
      q * entries Gᶜ.Adj Z Z ≤ Z.card ^ 2 + q * m * Z.card := by
  induction t generalizing U A B with
  | zero => exact ⟨A, hAX, B, hBX, by simp, pa.inner, pb.inner⟩
  | succ t ih =>
    have hf : 0 < 4 * d := by omega
    have hbase : K ≤ U.card := (Nat.le_mul_of_pos_left K (pow_pos hf _)).trans hU
    obtain ⟨S, hSU, T, hTU, hSm, hST, hratio, hv⟩ :=
      batch_of_not_rich G U hd hm (hK.trans hbase) (hfail U hUX hbase)
    have hnext : (4 * d) ^ t * K ≤ T.card := by
      apply Nat.le_of_mul_le_mul_left _ hf
      apply le_trans _ hratio
      calc
        4 * d * ((4 * d) ^ t * K) = (4 * d) ^ (t + 1) * K := by ring
        _ ≤ _ := hU
    obtain hp | hn := hv
    · obtain ⟨Y, hY, Z, hZ, hs, hy, hz⟩ := ih T (A ∪ S) B (hTU.trans hUX)
        (union_subset hAX (hSU.trans hUX)) hBX hnext
        (pa.extend (fun ⦃_ _⦄ h => G.adj_symm h) hSU hTU hSm hST hp) (pb.restrict hTU)
      rw [card_union_of_disjoint (pa.sep.mono_right hSU), hSm] at hs
      exact ⟨Y, hY, Z, hZ, by rw [Nat.succ_mul]; omega, hy, hz⟩
    · obtain ⟨Y, hY, Z, hZ, hs, hy, hz⟩ := ih T A (B ∪ S) (hTU.trans hUX)
        hAX (union_subset hBX (hSU.trans hUX)) hnext (pa.restrict hTU)
        (pb.extend (fun ⦃_ _⦄ h => Gᶜ.adj_symm h) hSU hTU hSm hST hn)
      rw [card_union_of_disjoint (pb.sep.mono_right hSU), hSm] at hs
      exact ⟨Y, hY, Z, hZ, by rw [Nat.succ_mul]; omega, hy, hz⟩

/-- Suppose `m,d > 0`, `K ≥ 2 d m`, and `|X| ≥ (4 d)^(2q) K`. Either `X` contains a set of
size at least `K` rich at denominators `d,4q` with at most `2m` exceptions, or it contains a
set `Y` of size at least `q m` with at most `2 |Y|² / q` ordered adjacencies in the graph or
its complement (the density comparison is written without division). -/
public theorem rich_or_sparse {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) {d q m K : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : d * (2 * m) ≤ K)
    (hX : (4 * d) ^ (2 * q) * K ≤ X.card) :
    (∃ U ⊆ X, K ≤ U.card ∧ RichOn G U d (4 * q) (2 * m)) ∨
    ∃ Y ⊆ X, q * m ≤ Y.card ∧ (q * entries G.Adj Y Y ≤ 2 * Y.card ^ 2 ∨
      q * entries Gᶜ.Adj Y Y ≤ 2 * Y.card ^ 2) := by
  by_cases hex : ∃ U ⊆ X, K ≤ U.card ∧ RichOn G U d (4 * q) (2 * m)
  · exact Or.inl hex
  right
  have hempty (r : V → V → Prop) [DecidableRel r] : Pile r q m ∅ X := by
    constructor <;> simp [entries_eq_sum]
  obtain ⟨Y, hY, Z, hZ, hsize, ha, hb⟩ := accumulate G X hd hm hK
    (fun U hUX hKU hrich => hex ⟨U, hUX, hKU, hrich⟩) (2 * q) X ∅ ∅ Subset.rfl
    (empty_subset X) (empty_subset X) hX (hempty _) (hempty _)
  simp only [card_empty, zero_add, Nat.mul_assoc] at hsize
  by_cases hy : q * m ≤ Y.card
  · exact ⟨Y, hY, hy, Or.inl (by nlinarith only [ha, Nat.mul_le_mul_right Y.card hy])⟩
  · have hz : q * m ≤ Z.card := by omega
    exact ⟨Z, hZ, hz, Or.inr (by nlinarith only [hb, Nat.mul_le_mul_right Z.card hz])⟩

end MathlibExt.GraphTheory.RamseyInducedSizes

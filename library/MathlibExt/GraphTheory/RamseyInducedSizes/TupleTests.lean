/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RichDiversity
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneous tests for bounded-size vertex tuples

For each uniformity up to `K`, one test set records all vertices where a pair of tuples differs
in neighbourhood multiplicity. Only tests above the separation threshold need to be sampled.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Large disagreement sets on `U` arising from pairs of equally sized subsets of `U` of size at
most `K`. Only sets of size at least `t` are included. -/
@[expose] public def tupleTests {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (K t : ℕ) : Finset (Finset V) :=
  ((range (K + 1)).biUnion fun j => ((U.powersetCard j) ×ˢ (U.powersetCard j)).image
    (fun xy => disagreements G U xy.1 xy.2)).filter fun D => t ≤ D.card

/-- Every member of `tupleTests G U K t` lies in `U` and has at least `t` elements. -/
public theorem tupleTest_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U D : Finset V} {K t : ℕ} (h : D ∈ tupleTests G U K t) : D ⊆ U ∧ t ≤ D.card := by
  obtain ⟨hm, ht⟩ := mem_filter.mp h
  obtain ⟨j, _, hmem⟩ := mem_biUnion.mp hm
  obtain ⟨xy, _, rfl⟩ := mem_image.mp hmem
  exact ⟨filter_subset _ _, ht⟩

/-- Bounded-size equal-cardinality subsets of `U` separated at threshold `t` yield one of the
test sets. -/
public theorem mem_tupleTests {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U x y : Finset V} {K t k : ℕ} (hx : x ⊆ U) (hy : y ⊆ U) (hcx : x.card = k)
    (hcy : y.card = k) (hk : k ≤ K) (ht : t ≤ (disagreements G U x y).card) :
    disagreements G U x y ∈ tupleTests G U K t := by
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), ?_⟩, ht⟩
  exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨mem_powersetCard.mpr ⟨hx,hcx⟩,
    mem_powersetCard.mpr ⟨hy,hcy⟩⟩, rfl⟩

/-- On a nonempty reservoir of order at most `n`, there are at most `(K+1) n^(2K)` distinct
large disagreement tests up to uniformity `K`. It suffices that the upper bound `n` is positive. -/
public theorem card_tupleTests_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (K t : ℕ) {n : ℕ} (hn : 1 ≤ n) (hU : U.card ≤ n) :
    (tupleTests G U K t).card ≤ (K + 1) * n ^ (2 * K) := by
  apply (card_filter_le ..).trans (card_biUnion_le.trans ?_)
  refine le_trans (b := ∑ _j ∈ range (K + 1), n ^ (2 * K)) (sum_le_sum fun j hj => ?_) ?_
  · apply card_image_le.trans
    rw [card_product, card_powersetCard, two_mul, pow_add]
    have hbound := (Nat.choose_le_pow U.card j).trans ((Nat.pow_le_pow_left hU j).trans
      (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hj))))
    exact Nat.mul_le_mul hbound hbound
  · simp

/-- Restricting multiplicity disagreements from `U` to a subset `Y` intersects the original
separation set with `Y`. -/
public theorem disagreements_restrict {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U Y : Finset V} (hY : Y ⊆ U) (x y : Finset V) :
    disagreements G Y x y = Y ∩ disagreements G U x y := by
  ext v
  simp only [disagreements, mem_filter, mem_inter]
  exact ⟨fun h => ⟨h.1, hY h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end MathlibExt.GraphTheory.RamseyInducedSizes

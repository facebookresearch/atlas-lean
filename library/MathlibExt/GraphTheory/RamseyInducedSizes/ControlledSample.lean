/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.CollisionAverage
public import MathlibExt.GraphTheory.RamseyInducedSizes.SimultaneousCapture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampling a degree-discrepancy reservoir

One sample preserves a prescribed family of large subsets and simultaneously leaves a linear
number of vertices in degree classes of controlled multiplicity.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Let `U` be rich at denominators `d ≥ q > 0` and budget `b`. Sample `0 < m ≤ U.card/2`
with `η U.card ≤ m` and `0 < η ≤ 1/q²`. If each test set in `F` occupies a `δ ≥ 0` fraction of
`U` and `F.card * exp (-δ² m / 16) < 1/2`, there is an `m`-subset capturing at least `δ m / 2`
vertices of every test set. At least half of `U` has degree into this sample of multiplicity
below `4 (2b + 20 U.card / (η √U.card))`, measured among all of `U`. -/
public theorem exists_collision_controlled_sample {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (F : Finset (Finset V)) {d q b m : ℕ}
    (hr : RichOn G U d q b) (hq : 0 < q) (hd : q ≤ d) {η δ : ℝ} (hη : 0 < η)
    (heta : (q : ℝ) ^ 2 * η ≤ 1) (hm : 0 < m) (hhalf : 2 * m ≤ U.card) (hmlo : η * U.card ≤ m)
    (hδ : 0 ≤ δ) (hF : ∀ D ∈ F, D ⊆ U ∧ δ * U.card ≤ D.card)
    (hloss : F.card * Real.exp (-(δ ^ 2 * m) / 16) < 1 / 2) :
    ∃ X ∈ U.powersetCard m, (∀ D ∈ F, δ * m / 2 ≤ ((X ∩ D).card : ℝ)) ∧
      ∃ W ⊆ U, U.card ≤ 2 * W.card ∧ ∀ u ∈ W,
        ((U.filter fun v => (X.filter (G.Adj u)).card = (X.filter (G.Adj v)).card).card : ℝ) <
          4 * (2 * b + 20 * U.card / (η * Real.sqrt U.card)) := by
  classical
  let S := U.powersetCard m
  let N : ℝ := U.card
  let B : ℝ := 2 * b + 20 * N / (η * Real.sqrt N)
  have hmn : m ≤ U.card := by omega
  have hn : 0 < N := Nat.cast_pos.mpr (hm.trans_le hmn)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (by
    dsimp only [S]; rw [card_powersetCard]; exact Nat.choose_pos hmn)
  let bad := S.filter fun X => ∃ D ∈ F, ((X ∩ D).card : ℝ) < δ * m / 2
  have hex := simultaneous_capture U F hm hmn hδ hF
  have hbad : (bad.card : ℝ) < S.card / 2 := by
    apply lt_of_le_of_lt hex
    nlinarith only [mul_lt_mul_of_pos_right hloss hs]
  have hmean := sum_degree_collisions G U hr hq hd hη heta hm hhalf hmlo
  have hcap : (∑ X ∈ S, (collisionCount G U X : ℝ)) ≤ 2 * N * B / 2 * S.card := by
    apply hmean.trans_eq
    dsimp only [N,B,S]
    ring
  let light := S.filter fun X => (collisionCount G U X : ℝ) < 2 * N * B
  have hlight : (S.card : ℝ) ≤ 2 * light.card :=
    half_le_card_light S (collisionCount G U) (by positivity) hcap
  have hlt : bad.card < light.card := by
    exact_mod_cast (by linarith only [hbad,hlight] : (bad.card : ℝ) < light.card)
  obtain ⟨X, hX, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hXS, hsmall⟩ := mem_filter.mp hX
  refine ⟨X, hXS, fun D hD => le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨hXS, D, hD, h⟩)), ?_⟩
  let f u := (U.filter fun v => (X.filter (G.Adj u)).card = (X.filter (G.Adj v)).card).card
  let W := U.filter fun v => (f v : ℝ) < 4 * B
  have hc : (∑ v ∈ U, (f v : ℝ)) ≤ 4 * B / 2 * U.card := by
    rw [← Nat.cast_sum]
    change (collisionCount G U X : ℝ) ≤ 4 * B / 2 * N
    linarith only [hsmall]
  have hW : (U.card : ℝ) ≤ 2 * W.card := half_le_card_light U f (by positivity) hc
  exact ⟨W, filter_subset _ _, by exact_mod_cast hW, fun v hv => (mem_filter.mp hv).2⟩

end MathlibExt.GraphTheory.RamseyInducedSizes

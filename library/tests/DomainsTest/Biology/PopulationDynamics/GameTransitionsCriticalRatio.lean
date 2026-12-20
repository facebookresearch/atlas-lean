/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.GameTransitionsCriticalRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Critical-ratio checks on constant games and deterministic feedback -/

@[expose] public section

open Domains.Biology.PopulationDynamics.GameTransitions Filter Topology

-- The pair approximation degenerates on cycles: no update rule has a nonzero moment there.
example (r : UpdateRule) (N δ R S T x : ℝ) : pairMoments r N 2 δ R S T x = (0, 0) := by
  cases r <;> norm_num [pairMoments]

-- One game: the correction is empty and the classical rule is recovered.
example (G : DonationGame 0) {N k : ℕ} (hN : 2 ≤ N) (hk : 2 < k) {δ : ℝ} (hδ : 0 < δ) :
    1 - cooperatorFixation G .deathBirth N k δ (1 - 1 / N) <
      cooperatorFixation G .deathBirth N k δ (1 / N) ↔ (k : ℝ) < G.benefit 0 / G.cost := by
  simpa using deathBirth_critical_ratio G hN hk hδ

example (G : DonationGame 0) {N k : ℕ} (hN : 2 ≤ N) (hk : 2 < k) {δ : ℝ} (hδ : 0 < δ) :
    ¬ 1 - cooperatorFixation G .birthDeath N k δ (1 - 1 / N) <
      cooperatorFixation G .birthDeath N k δ (1 / N) := by
  rw [birthDeath_or_pairwise_critical_ratio G (Or.inl rfl) hN hk hδ]
  simp

private def mass (s : Fin 3) : StochasticMatrix.Distribution 1 where
  val j := if j = (if s = 2 then 0 else 1) then 1 else 0
  nonneg j := by split_ifs <;> norm_num
  sum_one := by simp

private def reset (s : Fin 3) : StochasticMatrix 1 where
  prob _ := (mass s).val
  nonneg _ := (mass s).nonneg
  row_sum _ := (mass s).sum_one

private theorem reset_power (s : Fin 3) (t : ℕ) (i j : Fin 2) :
    (reset s).matPow (t + 1) i j = (mass s).val j := by
  induction t generalizing i with
  | zero => simp [StochasticMatrix.matPow, reset]
  | succ t ih =>
    change ∑ z, (mass s).val z * (reset s).matPow (t + 1) z j = (mass s).val j
    simp only [ih, ← Finset.sum_mul, (mass s).sum_one, one_mul]

private noncomputable def feedback : DonationGame 1 where
  cost := 1
  benefit i := if i = 0 then 4 else 2
  cost_pos := by norm_num
  cost_lt_benefit i := by split <;> norm_num
  benefit_le_first i := by split <;> norm_num
  transition := reset
  law := mass
  mixes s i j := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact (reset_power s a i j).symm

-- Both static games have b/c < 8, but global transitions favor cooperation under death–birth.
example : 1 - cooperatorFixation feedback .deathBirth 500 8 (1 / 1000) (1 - 1 / 500) <
    cooperatorFixation feedback .deathBirth 500 8 (1 / 1000) (1 / 500) := by
  apply (deathBirth_two_state_independent feedback (p := 0) (q := 1)
    (fun _ => by norm_num [feedback, reset, mass]) (fun _ => by norm_num [feedback, reset, mass])
    (by decide) (by decide) (by norm_num)).2
  norm_num [feedback]

-- In the pair approximation birth–death runs twice as fast as pairwise comparison locally;
-- both the drift and the variance change, leaving their ratio invariant.
example : pairMoments .birthDeath 500 4 (1 / 1000) 3 (-1) 2 (1 / 2) =
    (2 * (pairMoments .pairwiseComparison 500 4 (1 / 1000) 3 (-1) 2 (1 / 2)).1,
     2 * (pairMoments .pairwiseComparison 500 4 (1 / 1000) 3 (-1) 2 (1 / 2)).2) := by
  norm_num [pairMoments]

-- The same feedback is exactly at the strict pairwise-comparison threshold, not above it.
example : ¬ 1 - cooperatorFixation feedback .pairwiseComparison 500 8 (1 / 1000) (1 - 1 / 500) <
    cooperatorFixation feedback .pairwiseComparison 500 8 (1 / 1000) (1 / 500) := by
  apply mt (benefit_gap_gt_twice_cost (N := 500) (k := 8) (δ := 1 / 1000) feedback (Or.inr rfl)
    (fun _ => by norm_num [feedback, reset, mass]) (fun _ => by norm_num [feedback, reset, mass])
    (by decide) (by decide) (by norm_num)).mp
  norm_num [feedback]

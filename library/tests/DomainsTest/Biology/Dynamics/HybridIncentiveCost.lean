/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.HybridIncentiveCost

/-!
# Tests for hybrid institutional incentives

With two players there is a single transient state, the fundamental matrix is the reciprocal of
the probability of leaving it, and the hybrid cost pays `θ * min (1 / a) (1 / b)` per visit, the
cheaper of `θ / a` and `θ / b` when `θ ≥ 0`. The long-run frequency of cooperation with two
players is the Fermi function of `β (δ + θ)`; the threshold for one half is `-δ`; and with two
players and `β = 1`, the frequency is at least `3 / 4` exactly when `θ ≥ log 3 - δ`. With two
players and both efficiencies equal to one, both pure incentives cost as much as the hybrid one.
-/
open Domains.Biology.Dynamics.InstitutionalIncentiveCost

namespace DomainsTest.Biology.Dynamics.HybridIncentiveCost

/-- The Fermi steps from the single transient state of two players. -/
theorem fermiStep_two (β δ θ : ℝ) (up : Bool) :
    fermiStep 2 β δ θ 0 up = 1 / 4 / (1 + Real.exp ((if up then -β else β) * (δ + θ))) := by
  simp only [fermiStep]
  norm_num

/-- Both Fermi steps from the single transient state of two players are positive. -/
theorem fermiStep_two_pos (β δ θ : ℝ) (up : Bool) : 0 < fermiStep 2 β δ θ 0 up := by
  rw [fermiStep_two]
  positivity

/-- With two players, the fundamental matrix is the reciprocal of the probability of leaving the
single transient state. -/
theorem fundamentalMatrix_two (β δ θ : ℝ) :
    fundamentalMatrix 2 β δ θ 0 0 =
      1 / (fermiStep 2 β δ θ 0 true + fermiStep 2 β δ θ 0 false) := by
  let : Unique (Fin (2 - 1)) := inferInstanceAs (Unique (Fin 1))
  rw [fundamentalMatrix, Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_unique]
  have h : (1 - transientMatrix 2 β δ θ) default default =
      fermiStep 2 β δ θ 0 true + fermiStep 2 β δ θ 0 false := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, transientMatrix, ite_true]
    rw [show (default : Fin (2 - 1)) = 0 from rfl]
    ring
  rw [h, Ring.inverse_eq_inv']
  simp

/-- With two players, the long-run frequency of cooperation is the Fermi function of
`β (δ + θ)`. -/
example (β δ θ : ℝ) : cooperationFrequency 2 β δ θ = Real.sigmoid (β * (δ + θ)) := by
  have hρ : 0 < Domains.Biology.Ecology.PairwiseComparisonRanking.fixation Real.sigmoid β 2
      (fun _ => -(δ + θ)) :=
    Domains.Biology.Ecology.PairwiseComparisonRanking.fixation_pos
      (fun x => Real.sigmoid_pos x) two_ne_zero
  have h := fixation_div_fixation le_rfl β δ θ
  rw [div_eq_iff hρ.ne'] at h
  rw [cooperationFrequency, h, Real.sigmoid_def]
  have he := Real.exp_pos (β * (((2 : ℕ) : ℝ) - 1) * (δ + θ))
  have hn : Real.exp (-(β * (δ + θ))) * Real.exp (β * (δ + θ)) = 1 := by
    rw [← Real.exp_add]; simp
  push_cast at he ⊢
  rw [show β * ((2 : ℝ) - 1) * (δ + θ) = β * (δ + θ) by ring] at he ⊢
  field_simp
  nlinarith [hn]

/-- The threshold for a frequency of one half is `-δ`, the incentive that makes cooperators and
defectors equally fit. -/
example (N : ℕ) (β δ : ℝ) : cooperationThreshold N β δ (1 / 2) = -δ := by
  norm_num [cooperationThreshold]

/-- With two players and `β = 1`, the frequency of cooperation is at least `3 / 4` exactly when
`θ ≥ log 3 - δ`. -/
example (δ θ : ℝ) : 3 / 4 ≤ cooperationFrequency 2 1 δ θ ↔ Real.log 3 - δ ≤ θ := by
  rw [le_cooperationFrequency_iff le_rfl one_pos δ θ (by norm_num) (by norm_num),
    cooperationThreshold]
  norm_num

/-- With two players the hybrid incentive pays `θ * min (1 / a) (1 / b)` per visit of the single
transient state, the cheaper of `θ / a` and `θ / b` when `θ ≥ 0`. -/
example (β δ θ a b : ℝ) :
    hybridCost 2 β δ θ a b = θ * fundamentalMatrix 2 β δ θ 0 0 * min (1 / a) (1 / b) := by
  let : Unique (Fin (2 - 1)) := inferInstanceAs (Unique (Fin 1))
  simp only [hybridCost, show 2 ≤ 2 from le_rfl, dite_true, Fintype.sum_unique]
  rw [show (default : Fin (2 - 1)) = 0 from rfl]
  norm_num
  ring

/-- With both efficiencies equal to one and two players, the hybrid incentive costs as much as
reward alone and as much as punishment alone. -/
example (β δ θ : ℝ) :
    hybridCost 2 β δ θ 1 1 = expectedCost true 2 β δ θ ∧
      hybridCost 2 β δ θ 1 1 = expectedCost false 2 β δ θ := by
  constructor
  · simpa using hybridCost_eq_reward le_rfl β δ θ one_pos one_pos (by norm_num)
  · simpa using hybridCost_eq_punishment le_rfl β δ θ one_pos one_pos (by norm_num)

/-- Without incentive the hybrid incentive costs nothing. -/
example (N : ℕ) (β δ a b : ℝ) : hybridCost N β δ 0 a b = 0 := (hybridCost_zero N β δ a b).1

end DomainsTest.Biology.Dynamics.HybridIncentiveCost

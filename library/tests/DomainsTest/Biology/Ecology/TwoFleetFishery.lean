/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoFleetFishery

/-!
# Tests for the two-fleet fishery with quadratic harvesting

* Values of the equilibrium stock, the sustainable harvest and the payoffs, from the definitions.
* With `r = K = q = E = 1` (`K₀ = 1 / 2`), the constant `1 / 2` solves the harvested equation
  (derivative checked by hand), every solution from `N(0) > 0` is the logistic curve, and the
  stability notions are not vacuous: solutions start at every `N(0) > 0`.
* A high-cost game (`r = K = q = P = 1`, `C = 2`) whose threshold is negative: every best
  response is `0` and `(0, 0)` is its only Nash equilibrium.
* The numerical example of the proposition: the best response to `1` is `1`, and the best
  response to `5`, above the threshold `√27 - 1`, is `0`.
-/

open Real Filter Set MathlibExt.GameTheory
open scoped NNReal Topology

namespace DomainsTest.Biology.Ecology.TwoFleetFishery

open Domains.Biology.Ecology.TwoFleetFishery

/-! ### Values -/

example : equilibriumStock 1 1 1 1 = 1 / 2 := by norm_num [equilibriumStock]

example : equilibriumStock 2 3 0 5 = 3 := by norm_num [equilibriumStock]

example : sustainableHarvest 1 1 1 1 = 1 / 4 := by
  norm_num [sustainableHarvest, equilibriumStock]

example : (fisheryGame 1 1 1 1 1).payoff 0 (fun _ => 1) = -8 / 9 := by
  norm_num [fisheryGame]

/-- The payoff is the value of the fleet's share of the sustainable harvest, less its cost. -/
example : (fisheryGame 1 1 1 1 1).payoff 1 (fun _ => 1) =
    1 * ((1 : ℝ) / (1 + 1) * sustainableHarvest 1 1 1 (1 + 1)) - 1 * 1 := by
  simpa using payoff_eq_share (P := 1) (C := 1) one_pos one_pos one_pos (fun _ => 1) 1

/-! ### The stock with `r = K = q = E = 1` -/

private theorem equilibriumStock_one : equilibriumStock 1 1 1 1 = 1 / 2 := by
  norm_num [equilibriumStock]

/-- The constant `1 / 2` solves `N' = N (1 - N) - N²` (derivative checked by hand). -/
theorem isSolution_const_half : IsSolution 1 1 1 1 (fun _ => 1 / 2) := by
  intro t _
  have h : HasDerivWithinAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 (Ici 0) t := hasDerivWithinAt_const _ _ _
  convert h using 1
  norm_num

/-- A solution from `N(0) = 2 > K₀` exists, so the stability statement is not vacuous. -/
example : ∃ N : ℝ → ℝ, IsSolution 1 1 1 1 N ∧ N 0 = 2 :=
  ⟨_, isSolution_logistic one_pos one_pos zero_le_one zero_le_one two_pos,
    MathlibExt.Biology.Dynamics.Logistic.logistic_zero _
      (equilibriumStock_pos one_pos one_pos zero_le_one zero_le_one).ne'⟩

/-- The constant solution is the logistic curve from `1 / 2`, which stays at `1 / 2`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    MathlibExt.Biology.Dynamics.Logistic.logistic 1 (1 / 2) (1 / 2) t = 1 / 2 := by
  have h := isSolution_const_half.eq_logistic one_pos one_pos zero_le_one zero_le_one
    (by norm_num) ht
  rw [equilibriumStock_one] at h
  exact h.symm

example (N : ℝ → ℝ) (hN : IsSolution 1 1 1 1 N) (h0 : 0 < N 0) :
    Tendsto N atTop (𝓝 (1 / 2)) := by
  have h := (isGloballyStable_equilibriumStock (r := 1) (K := 1) (q := 1) (E := 1) one_pos
    one_pos zero_le_one zero_le_one).2 N hN h0
  rwa [equilibriumStock_one] at h

/-! ### A high-cost game: `r = K = q = P = 1`, `C = 2` -/

private theorem threshold_neg : (1 : ℝ) * (√(1 / (1 * 2)) - 1 / (1 * 1)) < 0 := by
  have h : √(1 / (1 * 2) : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  linarith

private theorem highCost_bestResponse (e : ℝ) (he : 0 ≤ e) : bestResponse 1 1 1 1 2 e = 0 :=
  (two_fleet_fishery_nash_equilibrium one_pos one_pos one_pos one_pos two_pos).2.2.2.1 e
    (threshold_neg.le.trans he)

/-- Every effort but `0` is worse than `0` against any rival effort. -/
example (σ : Fin 2 → ℝ≥0) (t : ℝ≥0) :
    (fisheryGame 1 1 1 1 2).IsBestResponse 0 σ t ↔ t = 0 := by
  rw [isBestResponse_zero_iff one_pos one_pos one_pos one_pos two_pos,
    highCost_bestResponse _ (σ 1).coe_nonneg, NNReal.coe_eq_zero]

/-- `(0, 0)` is the only Nash equilibrium of the high-cost game. -/
example (σ : Fin 2 → ℝ≥0) : (fisheryGame 1 1 1 1 2).IsNash σ ↔ σ = 0 := by
  rw [isNash_iff one_pos one_pos one_pos one_pos two_pos,
    highCost_bestResponse _ (σ 1).coe_nonneg, highCost_bestResponse _ (σ 0).coe_nonneg,
    NNReal.coe_eq_zero, NNReal.coe_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-! ### The numerical example: `r = P = 1`, `q = C = 1 / √27`, `K = √27` -/

private theorem example_threshold_eq :
    (1 : ℝ) * (√(1 / (1 / √27 * (1 / √27))) - 1 / (1 / √27 * √27)) = √27 - 1 := by
  have hs : 0 < √(27 : ℝ) := by positivity
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num),
    one_div_mul_cancel hs.ne']
  norm_num

/-- The best response to the effort `1` is `1`, the root of the cubic `(x + 2)³ = 27 (2 - x)`. -/
example : bestResponse 1 √27 (1 / √27) 1 (1 / √27) 1 = 1 := by
  have hs : 0 < √(27 : ℝ) := by positivity
  have h2 : (2 : ℝ) < √27 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hlt : (1 : ℝ) < 1 * (√(1 / (1 / √27 * (1 / √27))) - 1 / (1 / √27 * √27)) := by
    rw [example_threshold_eq]
    linarith
  have h := ((two_fleet_fishery_nash_equilibrium one_pos hs (by positivity) one_pos
    (by positivity)).2.2.1 1 zero_le_one hlt).2.2 1
  refine (h.1 ?_).symm
  have hqK : (1 : ℝ) / (1 / √27 * √27) = 1 := by rw [one_div_mul_cancel hs.ne']; norm_num
  have hA : (1 : ℝ) ^ 2 * 1 / (1 / √27 * (1 / √27)) = 27 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [hqK, hA]
  norm_num

/-- Above the threshold `√27 - 1`, the best response is `0`. -/
example : bestResponse 1 √27 (1 / √27) 1 (1 / √27) 5 = 0 := by
  have hs : 0 < √(27 : ℝ) := by positivity
  have h5 : √(27 : ℝ) < 6 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact (two_fleet_fishery_nash_equilibrium one_pos hs (by positivity) one_pos
    (by positivity)).2.2.2.1 5 (by rw [example_threshold_eq]; linarith)

end DomainsTest.Biology.Ecology.TwoFleetFishery

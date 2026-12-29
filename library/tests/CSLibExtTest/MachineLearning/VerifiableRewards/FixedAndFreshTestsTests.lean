/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.VerifiableRewards.FixedAndFreshTests

/-!
# Rewards from fixed tests and from fresh tests under a KL penalty: tests

Three programs with reference probabilities `1/4, 1/4, 1/2`, the first one correct:

* fixed tests passed by the first two programs: the probability of the correct program is `1/3`
  when `e^{1/β} = 2` and `3/8` when `e^{1/β} = 3`, below the ceiling `1/2`, which is its limit;
* fixed tests passed by the correct program only: the limit is `1`;
* fresh tests with `e = (0, 1/2, 1/2)` and one test: the probability of the correct program tends
  to `1` (all programs are wrong but one);
* fixed tests drawn at random, passed by the second program with probability `1/2`: the mean
  ceiling is at least `2/3`.

With the reference probabilities `1/2, 1/4, 1/4` and `e^{1/β} = 4`, the fresh-tests bound on the
wrong programs is `1/2`.
-/

public section

namespace CSLibExtTest.MachineLearning.VerifiableRewards.FixedAndFreshTestsTests

open Finset Filter Topology
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.VerifiableRewards

-- The reference weights `1/4, 1/4, 1/2`.
private noncomputable def w : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

-- The reference probability with these weights.
private noncomputable def μ : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [w]]
    simp [w, Fin.sum_univ_three]
    norm_num)

-- The values of the reference probability.
private theorem μ_apply (i : Fin 3) : (μ i).toReal = w i := by
  rw [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by fin_cases i <;> norm_num [w])]

-- The masses of the sets used below.
private theorem mass_μ : mass μ {0} = 1 / 4 ∧ mass μ {0, 1} = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · simp [mass, μ_apply, w]
  · rw [mass, Finset.sum_pair (by decide), μ_apply, μ_apply]
    norm_num [w]

-- With fixed tests passed by the first two programs, the ceiling is `1/2`, and it is the limit.
example : Tendsto (fun β ↦ mass (optimalPolicy (fixedTestsReward {0, 1}) (fun _ : Unit ↦ μ) β ())
    {0}) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (mass_optimalPolicy_fixedTestsReward (fun _ : Unit ↦ μ) () (C := {0}) (S := {0, 1})
    (by decide)).2.1
  rw [mass_μ.1, mass_μ.2] at h
  convert h using 2
  norm_num

-- The probability of the correct program when `e^{1/β} = c`, for fixed tests passed by the first
-- two programs.
private theorem mass_fixed (c : ℝ) (hc : 0 < c) :
    mass (optimalPolicy (fixedTestsReward {0, 1}) (fun _ : Unit ↦ μ) (1 / Real.log c) ())
      {0} = c / (2 * c + 2) := by
  rw [mass, Finset.sum_singleton, optimalPolicy_toReal, partitionFunction]
  simp only [Fin.sum_univ_three, fixedTestsReward, μ_apply, w]
  simp [Real.exp_log hc]
  field_simp
  ring

-- When `e^{1/β} = 2` the probability of the correct program is `1/3`, below the ceiling `1/2`.
example : mass (optimalPolicy (fixedTestsReward {0, 1}) (fun _ : Unit ↦ μ)
    (1 / Real.log 2) ()) {0} = 1 / 3 := by
  rw [mass_fixed 2 two_pos]
  norm_num

-- When `e^{1/β} = 3` it is `3/8`.
example : mass (optimalPolicy (fixedTestsReward {0, 1}) (fun _ : Unit ↦ μ)
    (1 / Real.log 3) ()) {0} = 3 / 8 := by
  rw [mass_fixed 3 (by norm_num)]
  norm_num

-- With fixed tests passed by the correct program only, the limit is `1`.
example : Tendsto (fun β ↦ mass (optimalPolicy (fixedTestsReward {0}) (fun _ : Unit ↦ μ) β ())
    {0}) (𝓝[>] 0) (𝓝 1) := by
  have h := (mass_optimalPolicy_fixedTestsReward (fun _ : Unit ↦ μ) () (C := {0}) (S := {0})
    subset_rfl).2.1
  rw [mass_μ.1, div_self (by norm_num)] at h
  exact h

-- Fresh tests with `e = (0, 1/2, 1/2)`: the probability of the correct program tends to `1`.
example : Tendsto (fun β ↦ mass (optimalPolicy (freshTestsReward ![0, 1 / 2, 1 / 2] 1)
    (fun _ : Unit ↦ μ) β ()) {0}) (𝓝[>] 0) (𝓝 1) := by
  refine ((mass_optimalPolicy_freshTestsReward (fun _ : Unit ↦ μ) () (C := {0})
    ![0, 1 / 2, 1 / 2] 1 (by rw [mass_μ.1]; norm_num) (fun y hy ↦ by
      rw [Finset.mem_singleton.1 hy]; rfl)).2 le_rfl fun y hy _ ↦ ?_)
  fin_cases y
  · exact absurd (Finset.mem_singleton_self 0) hy
  · norm_num
  · norm_num

-- The reference weights `1/2, 1/4, 1/4`.
private noncomputable def w' : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

-- The reference probability with these weights.
private noncomputable def μ' : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w' i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [w']]
    simp [w', Fin.sum_univ_three]
    norm_num)

-- With `e^{1/β} = 4`, the fresh-tests bound on the wrong programs is `1/2`.
example : mass (optimalPolicy (freshTestsReward ![0, 1 / 2, 1 / 2] 1) (fun _ : Unit ↦ μ')
    (1 / (2 * Real.log 2)) ()) {0}ᶜ ≤ 1 / 2 := by
  have hμ' : mass μ' {0} = 1 / 2 := by
    simp [mass, μ', PMF.ofFintype_apply, w']
  have h := (mass_optimalPolicy_freshTestsReward (fun _ : Unit ↦ μ') () (C := {0})
    ![0, 1 / 2, 1 / 2] 1 (by rw [hμ']; norm_num) (fun y hy ↦ by
      rw [Finset.mem_singleton.1 hy]; rfl)).1 (1 / (2 * Real.log 2))
    (by positivity) (1 / 2) (fun y hy _ ↦ by
      fin_cases y
      · exact absurd (Finset.mem_singleton_self 0) hy
      · norm_num
      · norm_num)
  refine h.trans (le_of_eq ?_)
  have he : Real.exp (-(1 - (1 - 1 / 2) ^ 1) / (1 / (2 * Real.log 2))) = 1 / 2 := by
    rw [show -(1 - (1 - (1 : ℝ) / 2) ^ 1) / (1 / (2 * Real.log 2)) = -Real.log 2 by
      field_simp; ring, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [he, hμ']
  norm_num

-- The law of the passing set: `{0}` and `{0, 1}` with probability `1/2` each.
private noncomputable def ν : PMF (Finset (Fin 3)) :=
  PMF.ofFintype (fun S ↦ if S = {0} ∨ S = {0, 1} then 2⁻¹ else 0) (by
    rw [Finset.sum_eq_add_of_mem {0} {0, 1} (mem_univ _) (mem_univ _) (by decide)
      (fun S _ hS ↦ by simp only [hS.1, hS.2, or_self, ↓reduceIte])]
    simp only [true_or, or_true, ↓reduceIte]
    exact ENNReal.inv_two_add_inv_two)

-- Fixed tests drawn at random: the mean ceiling is at least `2/3`.
example : 2 / 3 ≤ ∑ S, (ν S).toReal * (mass μ {0} / mass μ S) := by
  have hq : ∀ y, ∑ S, (ν S).toReal * (if y ∈ S then 1 else 0) =
      (![1, 1 / 2, 0] : Fin 3 → ℝ) y := by
    intro y
    rw [Finset.sum_eq_add_of_mem {0} {0, 1} (mem_univ _) (mem_univ _) (by decide)
      (fun S _ hS ↦ by simp [ν, PMF.ofFintype_apply, hS.1, hS.2])]
    fin_cases y <;> simp [ν, PMF.ofFintype_apply]
    norm_num
  have h := (mass_optimalPolicy_randomFixedTests (fun _ : Unit ↦ μ) () (C := {0}) ν
    (fun S hS ↦ by
      simp only [ν, PMF.ofFintype_apply, ne_eq, ite_eq_right_iff, ENNReal.inv_eq_zero,
        ENNReal.ofNat_ne_top, imp_false, not_not] at hS
      rcases hS with rfl | rfl <;> decide) _ hq).2.2.1 (by rw [mass_μ.1]; norm_num)
  refine le_trans (le_of_eq ?_) h
  rw [mass_μ.1, show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide, Finset.sum_pair (by decide),
    μ_apply, μ_apply]
  norm_num [w]

end CSLibExtTest.MachineLearning.VerifiableRewards.FixedAndFreshTestsTests

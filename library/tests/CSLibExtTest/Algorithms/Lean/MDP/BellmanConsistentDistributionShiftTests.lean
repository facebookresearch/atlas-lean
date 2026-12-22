/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentDistributionShift

/-!
# Tests for the Bellman-consistent distribution-shift coefficient

* General facts: the empty class has coefficient `0`, a singleton class has the ratio of its
  function, and `ν = μ` gives a coefficient at most `1` (from the density-ratio bound).
* A two-state example (`coinMDP`): states `Bool`, one action, reward `0`, every transition `1/2`
  and discount `1/2`. The function `bump`, equal to `1/3` at `false` and `1` at `true`, has
  Bellman image `1/3`, so its Bellman residual is `0` at `false` and `2/3` at `true`. Point
  masses then exhibit both conventions: the ratio `0 / 0` at `false` gives `0`, and a positive
  numerator over a zero denominator gives `⊤`.
* The linear class cannot be dropped from `bellmanConsistentDistributionShift_le_of_linear`:
  `coinMDP` is linear in the constant feature `1`, the feature covariance `weightedGram` under
  every `μ` is the identity of size one, with spectrum `{1}`, and `‖φ‖² = 1`, so for a linear
  class the coefficient is at most `1`. Yet for the class `{bump}`, which is not linear, and the
  data distribution `μ` at `false`, the coefficient at the normalized discounted occupancy of the
  policy from `false` is `⊤`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentDistributionShiftTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open MathlibExt.Probability.Statistics.GLM.IRLS
open scoped ENNReal
open Matrix

/-! ## General facts -/

example {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ : ℝ) (ν μ : PMF (S × A))
    (π : StochasticPolicy S A) : bellmanConsistentDistributionShift M γ ν μ ∅ π = 0 := by
  simp [bellmanConsistentDistributionShift]

example {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ : ℝ) (ν μ : PMF (S × A))
    (π : StochasticPolicy S A) (f : S × A → ℝ) :
    bellmanConsistentDistributionShift M γ ν μ {f} π =
      (ν.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2)) /
        μ.expectENN fun p => ENNReal.ofReal ((f p - stochQBellman M γ π f p) ^ 2) := by
  simp [bellmanConsistentDistributionShift]

example {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ : ℝ) (μ : PMF (S × A))
    (F : Set (S × A → ℝ)) (π : StochasticPolicy S A) :
    bellmanConsistentDistributionShift M γ μ μ F π ≤ 1 :=
  (bellmanConsistentDistributionShift_le_iSup_div M γ μ μ F π).trans
    (iSup_le fun _ => ENNReal.div_self_le_one)

/-! ## A two-state example -/

/-- Two states, one action, reward `0` and every transition `1/2`. -/
noncomputable def coinMDP : MDP Bool Unit ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

theorem coinMDP_stochastic : coinMDP.Stochastic :=
  ⟨fun _ _ _ => by norm_num [coinMDP], fun _ _ => by norm_num [coinMDP]⟩

/-- The only policy, which takes the one action. -/
noncomputable def unitPolicy : StochasticPolicy Bool Unit :=
  StochasticPolicy.ofDet fun _ => ()

theorem unitPolicy_prob (s : Bool) (a : Unit) : unitPolicy.prob s a = 1 := by
  simp [unitPolicy, StochasticPolicy.ofDet_prob]

/-- `1/3` at `false` and `1` at `true`. -/
noncomputable def bump (p : Bool × Unit) : ℝ :=
  if p.1 then 1 else 1 / 3

theorem stochQBellman_bump : stochQBellman coinMDP (1 / 2) unitPolicy bump = fun _ => 1 / 3 := by
  funext p
  rw [stochQBellman_apply]
  simp [qValue, coinMDP, StochasticPolicy.expect, unitPolicy_prob, bump]
  norm_num

theorem residual_bump (p : Bool × Unit) :
    bump p - stochQBellman coinMDP (1 / 2) unitPolicy bump p = if p.1 then 2 / 3 else 0 := by
  rw [stochQBellman_bump]
  rcases p with ⟨_ | _, _⟩ <;> norm_num [bump]

-- A positive numerator over a zero denominator gives `⊤`.
example : bellmanConsistentDistributionShift coinMDP (1 / 2) (PMF.pure (true, ()))
    (PMF.pure (false, ())) {bump} unitPolicy = ⊤ := by
  simp only [bellmanConsistentDistributionShift, _root_.iSup_singleton, residual_bump]
  simp only [PMF.expectENN_eq_sum, PMF.pure_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.univ_punit, Finset.sum_singleton]
  norm_num
  exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

-- `0 / 0 = 0`: both distributions sit where the residual vanishes.
example : bellmanConsistentDistributionShift coinMDP (1 / 2) (PMF.pure (false, ()))
    (PMF.pure (false, ())) {bump} unitPolicy = 0 := by
  simp only [bellmanConsistentDistributionShift, _root_.iSup_singleton, residual_bump]
  simp [PMF.expectENN_eq_sum]

/-! ## The linear class cannot be dropped -/

/-- The constant feature `1`. -/
def oneFeature (_ : Bool) (_ : Unit) : Fin 1 → ℝ := ![1]

theorem coinMDP_prob (s : Bool) (a : Unit) (s' : Bool) :
    coinMDP.prob s a s' = oneFeature s a ⬝ᵥ ![1 / 2] := by
  simp [coinMDP, oneFeature, dotProduct]

theorem coinMDP_reward (s : Bool) (a : Unit) : coinMDP.reward s a = oneFeature s a ⬝ᵥ ![0] := by
  simp [coinMDP, oneFeature, dotProduct]

theorem oneFeature_dotProduct (s : Bool) (a : Unit) : oneFeature s a ⬝ᵥ oneFeature s a ≤ 1 := by
  simp [oneFeature, dotProduct]

-- The feature covariance under every `μ` is the `1 × 1` identity, whose spectrum is `{1}`.
theorem weightedGram_oneFeature (μ : PMF (Bool × Unit)) :
    weightedGram (Matrix.of fun (p : Bool × Unit) (i : Fin 1) => oneFeature p.1 p.2 i)
      (fun p => (μ p).toReal) = 1 := by
  have hsum : ∑ p : Bool × Unit, (μ p).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun p _ => μ.apply_ne_top p,
      ← tsum_fintype (L := .unconditional _), μ.tsum_coe, ENNReal.toReal_one]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [weightedGram, Matrix.mul_apply, transpose_apply, Matrix.of_apply, oneFeature,
    diagonal_apply, mul_ite, mul_zero]
  simpa using hsum

theorem spectrum_weightedGram_oneFeature (μ : PMF (Bool × Unit)) :
    ∀ x ∈ spectrum ℝ (weightedGram (Matrix.of fun (p : Bool × Unit) (i : Fin 1) =>
      oneFeature p.1 p.2 i) fun p => (μ p).toReal), 1 ≤ x := by
  rw [weightedGram_oneFeature, spectrum.one_eq]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]

/-- The policy's state-action occupancy from `false` charges `(true, ())`. -/
theorem occupancyPMF_true_ne_zero :
    occupancyPMF coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) unitPolicy false
      (true, ()) ≠ 0 := by
  rw [occupancyPMF, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  simp only [MarkovDecision.occupancy, MarkovDecision.chainOccupancy, unitPolicy_prob, mul_one]
  set V := chainValue (stateKernel coinMDP unitPolicy.prob)
    (isRowStochastic_stateKernel coinMDP_stochastic unitPolicy.isRowStochastic_prob) (1 / 2)
    (by norm_num) (by norm_num) (indicatorReward true)
  have hP : ∀ s s', stateKernel coinMDP unitPolicy.prob s s' = 1 / 2 := fun s s' => by
    simp [stateKernel, coinMDP, unitPolicy_prob]
  have hV0 : ∀ s, 0 ≤ V s := chainValue_nonneg _ (by norm_num) (by norm_num)
    (fun s => by unfold indicatorReward; split_ifs <;> norm_num)
  have hVt : 1 ≤ V true := by
    have h := chainValue_eq (isRowStochastic_stateKernel coinMDP_stochastic
      unitPolicy.isRowStochastic_prob) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (indicatorReward true) true
    simp only [Fintype.sum_bool, hP, indicatorReward, ite_true] at h
    have := hV0 false
    have := hV0 true
    change V true = _ at h
    linarith
  have hVf : 0 < V false := by
    have h := chainValue_eq (isRowStochastic_stateKernel coinMDP_stochastic
      unitPolicy.isRowStochastic_prob) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (indicatorReward true) false
    simp only [Fintype.sum_bool, hP, indicatorReward] at h
    have := hV0 false
    change V false = _ at h
    norm_num at h
    linarith
  simp only [Fintype.sum_bool, Pi.single_apply]
  norm_num
  exact hVf

-- With the data at `false` and the occupancy from `false`, the class `{bump}` has coefficient `⊤`.
theorem bellmanConsistentDistributionShift_occupancyPMF_bump :
    bellmanConsistentDistributionShift coinMDP (1 / 2)
      (occupancyPMF coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) unitPolicy
        false) (PMF.pure (false, ())) {bump} unitPolicy = ⊤ := by
  have hnum : ((occupancyPMF coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      unitPolicy false).expectENN fun p =>
        ENNReal.ofReal ((bump p - stochQBellman coinMDP (1 / 2) unitPolicy bump p) ^ 2)) ≠ 0 := by
    rw [PMF.expectENN_eq_sum]
    intro h
    have h1 := Finset.sum_eq_zero_iff.mp h (true, ()) (Finset.mem_univ _)
    rw [residual_bump] at h1
    norm_num at h1
    exact occupancyPMF_true_ne_zero h1
  have hden : ((PMF.pure (false, ())).expectENN fun p =>
      ENNReal.ofReal ((bump p - stochQBellman coinMDP (1 / 2) unitPolicy bump p) ^ 2)) = 0 := by
    simp only [residual_bump]
    simp [PMF.expectENN_eq_sum]
  simp only [bellmanConsistentDistributionShift, _root_.iSup_singleton, hden]
  exact ENNReal.div_zero hnum

-- So the bound `B / κ = 1` of the linear theorem fails for this class, which is not linear.
example : ¬ bellmanConsistentDistributionShift coinMDP (1 / 2)
    (occupancyPMF coinMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) unitPolicy
      false) (PMF.pure (false, ())) {bump} unitPolicy ≤ ENNReal.ofReal (1 / 1) := by
  rw [bellmanConsistentDistributionShift_occupancyPMF_bump]
  simp

example : bump ∉ Function.uncurry '' linearQClass oneFeature := by
  rintro ⟨Q, hQ, hQb⟩
  obtain ⟨w, hw⟩ := mem_linearQClass.mp hQ
  have h1 := congrFun hQb (true, ())
  have h2 := congrFun hQb (false, ())
  simp only [Function.uncurry_apply_pair, hw, bump, oneFeature, dotProduct] at h1 h2
  norm_num at h1 h2
  linarith

-- For a linear class the theorem applies: the coefficient is at most `1 / 1` for every `ν`.
example (F : Set (Bool × Unit → ℝ)) (hF : F ⊆ Function.uncurry '' linearQClass oneFeature)
    (ν μ : PMF (Bool × Unit)) :
    bellmanConsistentDistributionShift coinMDP (1 / 2) ν μ F unitPolicy ≤ ENNReal.ofReal (1 / 1) :=
  bellmanConsistentDistributionShift_le_of_linear oneFeature ![0] (fun _ => ![1 / 2])
    coinMDP_prob coinMDP_reward hF μ one_pos (spectrum_weightedGram_oneFeature μ)
    oneFeature_dotProduct unitPolicy ν

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentDistributionShiftTest

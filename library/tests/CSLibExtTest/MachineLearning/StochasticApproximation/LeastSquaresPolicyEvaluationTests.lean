/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.LeastSquaresPolicyEvaluation
import MathlibExt.Probability.FiniteMarkovChainConstruction
import Mathlib.Tactic

/-!
# Tests for LSTD and LSPE

* One state and one feature equal to `1`, with reward `r₀` and discount `γ`: the projected Bellman
  equation reads `r₀ + γ θ - θ = 0`, so LSTD converges to `r₀ / (1 - γ)`.
* The two-state cycle `0 → 1 → 0`, which is periodic, with rewards `1` from state `0` and `0`
  from state `1`, discount `1/2` and one feature with values `1` and `2`: the projected Bellman
  equation reads `(1 - 3 θ) / 2 = 0`, so LSTD and LSPE with the unit step converge to `1/3`.
  The true values are `4/3` and `2/3`, and the projected values are `1/3` and `2/3`.
* Linear iterations: `θ (k + 1) = θ k / 2 + 1` converges to `2`.
-/

open MeasureTheory Filter Finset Matrix
open scoped Topology
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction
open Cslib.MachineLearning.StochasticApproximation.LeastSquaresPolicyEvaluation

namespace CSLibExtTest.MachineLearning.StochasticApproximation.LeastSquaresPolicyEvaluation

/-! ### One state -/

private def oneState : StochasticMatrix 0 where
  prob _ _ := 1
  nonneg _ _ := zero_le_one
  row_sum _ := by simp

private def oneLaw : StochasticMatrix.Distribution 0 where
  val _ := 1
  nonneg _ := zero_le_one
  sum_one := by simp

private theorem oneState_irreducible : oneState.IsIrreducible := fun i j =>
  ⟨1, one_pos, by fin_cases i; fin_cases j; simp [StochasticMatrix.matPow, oneState]⟩

private theorem oneState_stationary : oneState.IsStationary oneLaw := fun j => by
  simp [oneState, oneLaw]

-- The feature `1`.
private def ones : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

-- With one state and the feature `1`, LSTD converges to `r₀ / (1 - γ)`.
example (r₀ : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ᵐ ω ∂markovChainMeasure (finiteChainKernel oneState) (Measure.dirac 0),
      Tendsto (fun k : ℕ => ((k : ℝ)⁻¹ • ∑ t ∈ range k, vecMulVec (ones (ω t))
          (ones (ω t) - γ • ones (ω (t + 1))))⁻¹ *ᵥ
          ((k : ℝ)⁻¹ • ∑ t ∈ range k, r₀ • ones (ω t)))
        atTop (𝓝 fun _ => r₀ / (1 - γ)) := by
  obtain ⟨θs, hiff, hae⟩ := tendsto_lstd_lspe (isFiniteMarkovChain_markovChainMeasure oneState 0)
    oneState_irreducible oneLaw oneState_stationary (fun _ _ => r₀) (γ := γ) hγ0 hγ1 (d := 1)
    ones (fun v hv => funext fun i => by
      have := hv 0
      simpa [ones, dotProduct, Fin.sum_univ_one, Subsingleton.elim i 0] using this)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) one_pos (by linarith)
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hθs : θs = fun _ => r₀ / (1 - γ) := by
    refine ((hiff _).1 ?_).symm
    funext i
    simp [oneState, oneLaw, ones, dotProduct]
    field_simp
    ring
  filter_upwards [hae] with ω h
  rw [← hθs]
  exact h.2.1

/-! ### The two-state cycle -/

private def swap : StochasticMatrix 1 where
  prob i j := if i = j then 0 else 1
  nonneg _ _ := by split <;> norm_num
  row_sum i := by
    change (∑ j : Fin 2, if i = j then (0 : ℝ) else 1) = 1
    fin_cases i <;> norm_num [Fin.sum_univ_two]

private noncomputable def half : StochasticMatrix.Distribution 1 where
  val _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by change (∑ _ : Fin 2, (1 / 2 : ℝ)) = 1; norm_num

private theorem swap_irreducible : swap.IsIrreducible := by
  intro i j
  have two (g : Fin (1 + 1) → ℝ) : ∑ k, g k = g 0 + g 1 := Fin.sum_univ_two g
  fin_cases i <;> fin_cases j
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, swap, two]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, swap, two]⟩
  · exact ⟨1, by decide, by norm_num [StochasticMatrix.matPow, swap, two]⟩
  · exact ⟨2, by decide, by norm_num [StochasticMatrix.matPow, swap, two]⟩

private theorem swap_stationary : swap.IsStationary half := by
  intro j
  change (∑ i : Fin 2, (1 / 2 : ℝ) * (if i = j then 0 else 1)) = 1 / 2
  fin_cases j <;> norm_num [Fin.sum_univ_two]

-- The feature: `1` at state `0` and `2` at state `1`.
private def feat : Fin 2 → Fin 1 → ℝ := fun x _ => if x = 0 then 1 else 2

-- The reward: `1` from state `0` and `0` from state `1`.
private def rew : Fin 2 → Fin 2 → ℝ := fun x _ => if x = 0 then 1 else 0

-- On the cycle, the projected Bellman equation has the solution `1/3`, and LSTD and LSPE with
-- the unit step converge to it.
example (a : Fin 2) :
    ∀ᵐ ω ∂markovChainMeasure (finiteChainKernel swap) (Measure.dirac a),
      Tendsto (fun k : ℕ => ((k : ℝ)⁻¹ • ∑ t ∈ range k, vecMulVec (feat (ω t))
          (feat (ω t) - (1 / 2 : ℝ) • feat (ω (t + 1))))⁻¹ *ᵥ
          ((k : ℝ)⁻¹ • ∑ t ∈ range k, rew (ω t) (ω (t + 1)) • feat (ω t)))
        atTop (𝓝 fun _ => 1 / 3) ∧
      ∀ θ : ℕ → Fin 1 → ℝ, (∀ k, θ (k + 1) = θ k +
          ((k : ℝ)⁻¹ • ∑ t ∈ range k, vecMulVec (feat (ω t)) (feat (ω t)))⁻¹ *ᵥ
          ((k : ℝ)⁻¹ • ∑ t ∈ range k, rew (ω t) (ω (t + 1)) • feat (ω t) -
            ((k : ℝ)⁻¹ • ∑ t ∈ range k, vecMulVec (feat (ω t))
              (feat (ω t) - (1 / 2 : ℝ) • feat (ω (t + 1)))) *ᵥ θ k)) →
        Tendsto θ atTop (𝓝 fun _ => 1 / 3) := by
  obtain ⟨θs, hiff, hae⟩ := tendsto_lstd_lspe (isFiniteMarkovChain_markovChainMeasure swap a)
    swap_irreducible half swap_stationary rew (γ := 1 / 2) (by norm_num) (by norm_num) (d := 1)
    feat
    (fun v hv => funext fun i => by
      have := hv 0
      simpa [feat, dotProduct, Fin.sum_univ_one, Subsingleton.elim i 0] using this)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) one_pos (by norm_num)
  have hθs : θs = fun _ => 1 / 3 := by
    refine ((hiff _).1 ?_).symm
    funext i
    simp [Fin.sum_univ_two, swap, half, feat, rew, dotProduct]
    norm_num
  filter_upwards [hae] with ω h
  rw [← hθs]
  refine ⟨h.2.1, fun θ hθ => h.2.2 θ fun k _ => ?_⟩
  rw [hθ k, one_smul]

/-! ### Linear iterations -/

-- `θ (k + 1) = θ k / 2 + 1` converges to `2`.
example {θ : ℕ → Fin 1 → ℝ}
    (hθ : ∀ k, θ (k + 1) = ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ θ k + 1) :
    Tendsto θ atTop (𝓝 2) := by
  have hM : Tendsto (fun n => ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ n) atTop
      (𝓝 0) := by
    simp only [smul_pow, one_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  obtain ⟨θs, hiff, hlim⟩ := tendsto_of_tendsto_mulVec_add hM tendsto_const_nhds
    tendsto_const_nhds (Eventually.of_forall hθ)
  have h2 : (2 : Fin 1 → ℝ) = ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ 2 + 1 := by
    rw [smul_mulVec, one_mulVec]
    funext i
    simp
    norm_num
  rwa [(hiff 2).1 h2]

end CSLibExtTest.MachineLearning.StochasticApproximation.LeastSquaresPolicyEvaluation

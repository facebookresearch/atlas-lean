/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLCoefficientDial

/-!
# The coefficient of the divergence penalty as a dial: tests

Two answers, a uniform reference and the rewards `0` and `log 2`:

* the answer of largest reward has probability `1/2`, so the limiting level is `log 2`, and each
  level in `(0, log 2)` is reached by exactly one positive coefficient;
* the optimal policy at the coefficient `1/2` is `(1/5, 4/5)`, and it is the interpolation with
  exponent `2` of the optimal policy at the coefficient `1`.
-/

public section

namespace CSLibExtTest.MachineLearning.KLCoefficientDialTests

open MeasureTheory InformationTheory Cslib.MachineLearning.KLRegularizedReward
open Cslib.MachineLearning.KLCoefficientDial

/-- The uniform reference on two answers. -/
noncomputable def uniform : Unit → PMF (Fin 2) := fun _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

-- The reference gives each answer probability `1/2`.
theorem uniform_toReal (y : Fin 2) : (uniform () y).toReal = 1 / 2 := by
  simp [uniform, PMF.ofFintype_apply]

/-- The rewards `0` and `log 2`. -/
noncomputable def reward : Unit × Fin 2 → ℝ := fun p ↦ ![0, Real.log 2] p.2

-- Every answer has positive probability.
theorem uniform_ne_zero (y : Fin 2) : uniform () y ≠ 0 := fun h ↦ by
  have := uniform_toReal y
  rw [h, ENNReal.toReal_zero] at this
  norm_num at this

-- The answer of largest reward has probability `1/2`.
theorem maxRewardMass_eq : maxRewardMass reward uniform () = 1 / 2 := by
  have hq : ∀ y, uniform () y ≠ 0 := fun y h ↦ by
    have := uniform_toReal y
    rw [h, ENNReal.toReal_zero] at this
    norm_num at this
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hfilter : (Finset.univ.filter fun y : Fin 2 ↦ uniform () y ≠ 0 ∧
      ∀ y', uniform () y' ≠ 0 → reward ((), y') ≤ reward ((), y)) = {1} := by
    ext y
    fin_cases y
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false, not_and, not_forall]
      intro _
      exact ⟨1, hq 1, by simp [reward, hlog]⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp only [Fin.mk_one, Fin.isValue, iff_true]
      refine ⟨hq 1, fun y' _ ↦ ?_⟩
      fin_cases y' <;> simp [reward, hlog.le]
  rw [maxRewardMass, Finset.sum_filter]
  rw [Fin.sum_univ_two]
  have h0 : ¬ (uniform () 0 ≠ 0 ∧ ∀ y', uniform () y' ≠ 0 → reward ((), y') ≤ reward ((), 0)) := by
    intro h
    have := (Finset.ext_iff.1 hfilter 0).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp at this
  have h1 : uniform () 1 ≠ 0 ∧ ∀ y', uniform () y' ≠ 0 → reward ((), y') ≤ reward ((), 1) := by
    have := (Finset.ext_iff.1 hfilter 1).2 (Finset.mem_singleton_self _)
    exact (Finset.mem_filter.1 this).2
  simp only [h0, ↓reduceIte, uniform_toReal, zero_add]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]

-- The largest level is `log 2`, and the level `(log 2) / 2` is reached by exactly one positive
-- coefficient.
example : -Real.log (maxRewardMass reward uniform ()) = Real.log 2 ∧
    ∃ β, 0 < β ∧
      (klDiv (optimalPolicy reward uniform β ()).toMeasure (uniform ()).toMeasure).toReal =
        Real.log 2 / 2 ∧
      ∀ β', 0 < β' →
        (klDiv (optimalPolicy reward uniform β' ()).toMeasure (uniform ()).toMeasure).toReal =
          Real.log 2 / 2 → β' = β := by
  have hK : -Real.log (maxRewardMass reward uniform ()) = Real.log 2 := by
    rw [maxRewardMass_eq, one_div, Real.log_inv, neg_neg]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr : ∃ y₁ y₂, uniform () y₁ ≠ 0 ∧ uniform () y₂ ≠ 0 ∧
      reward ((), y₁) ≠ reward ((), y₂) := by
    exact ⟨0, 1, uniform_ne_zero 0, uniform_ne_zero 1, by simp [reward, hlog.ne]⟩
  obtain ⟨-, -, hlevel⟩ := klDiv_optimalPolicy_level reward uniform () hr
  obtain ⟨β, hβ, hkβ, huniq, -⟩ := hlevel (Real.log 2 / 2) (by rw [hK]; constructor <;> linarith)
  exact ⟨hK, β, hβ, hkβ, huniq⟩

-- The optimal policy at `1/2` is `(1/5, 4/5)`, and it is the interpolation with exponent `2` of
-- the optimal policy at `1`.
example : (optimalPolicy reward uniform (1 / 2) () 0).toReal = 1 / 5 ∧
    (optimalPolicy reward uniform (1 / 2) () 1).toReal = 4 / 5 ∧
    (optimalPolicy reward uniform (1 / 2) () 1).toReal =
      (uniform () 1).toReal ^ (1 - 2 : ℝ) * (optimalPolicy reward uniform 1 () 1).toReal ^ (2 : ℝ) /
        ∑ y' with uniform () y' ≠ 0,
          (uniform () y').toReal ^ (1 - 2 : ℝ) *
            (optimalPolicy reward uniform 1 () y').toReal ^ (2 : ℝ) := by
  have hZ : partitionFunction reward uniform (1 / 2) () = 5 / 2 := by
    rw [partitionFunction, Fin.sum_univ_two, uniform_toReal, uniform_toReal]
    simp only [reward, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [zero_div, Real.exp_zero, show Real.log 2 / (1 / 2) = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring_nf,
      Real.exp_log (by norm_num)]
    norm_num
  have hq1 : uniform () 1 ≠ 0 := fun h ↦ by
    have := uniform_toReal 1
    rw [h, ENNReal.toReal_zero] at this
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · rw [optimalPolicy_toReal, hZ, uniform_toReal]
    simp only [reward, Matrix.cons_val_zero]
    norm_num
  · rw [optimalPolicy_toReal, hZ, uniform_toReal]
    simp only [reward, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show Real.log 2 / (1 / 2) = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring_nf,
      Real.exp_log (by norm_num)]
    norm_num
  · have h := optimalPolicy_interpolation reward uniform () 1 2 1 hq1
    rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at h
    exact h

end CSLibExtTest.MachineLearning.KLCoefficientDialTests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedRewardEnsemble
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym

/-!
# Tests for KL-regularized reward maximization for the worst of several reward models

Both examples use a finite set of responses and `β > 0`.

* A dominated model: if `r_1 ≤ r_0` at the prompt, all the weight on `r_1` minimizes `F`, the tilted
  policy of `r_1` has worst-case value `β log Z(r_1)`, and it is the only distribution with that
  value.
* Three responses with the reference `(1/2, 1/2, 0)` and the rewards `(1, -1, 100)` and `(-1, 1,
  -100)`: the weights `(1/2, 1/2)` minimize `F`, its minimum is `0`, the reference has worst-case
  value `0` and is the only distribution with this value, and the point mass at the third response
  has the value `-∞`.
-/

namespace CSLibExtTest.MachineLearning.KLRegularizedRewardEnsemble

open MeasureTheory Finset Cslib.MachineLearning.KLRegularizedReward
open MathlibExt.Analysis.Convex.ConstrainedOptimization

/-- A dominated model: if `r_1 ≤ r_0` at the prompt, the weights `(0, 1)` minimize the
log-partition function on the simplex, the tilted policy of `r_1` has worst-case value
`β log Z(r_1)`, and it is the only distribution with that value. -/
example {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : Fin 2 → X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    (hdom : ∀ y, r 1 (x, y) ≤ r 0 (x, y)) :
    let mix : (Fin 2 → ℝ) → X × Y → ℝ := fun l p ↦ ∑ j, l j * r j p
    let F : (Fin 2 → ℝ) → ℝ := fun l ↦ β * Real.log (partitionFunction (mix l) πref β x)
    IsMinOn F (simplex 2) (Pi.single 1 1) ∧
      univ.inf' univ_nonempty (fun j ↦ promptObjective (r j) πref β x
        (optimalPolicy (mix (Pi.single 1 1)) πref β x)) = F (Pi.single 1 1) ∧
      ∀ δ, univ.inf' univ_nonempty (fun j ↦ promptObjective (r j) πref β x δ) =
        F (Pi.single 1 1) → δ = optimalPolicy (mix (Pi.single 1 1)) πref β x := by
  intro mix F
  have h := ensemble_maxMin_eq_minMax r πref hβ x
  have hS : (Pi.single 1 1 : Fin 2 → ℝ) ∈ simplex 2 :=
    mem_simplex.2 ⟨fun j ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hmin : IsMinOn F (simplex 2) (Pi.single 1 1) := by
    refine h.2.2.2 _ hS fun j hj ↦ ?_
    fin_cases j
    · simp at hj
    · apply le_antisymm
      · refine Finset.le_inf' _ _ fun i _ ↦ ?_
        fin_cases i
        · exact Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hdom y) ENNReal.toReal_nonneg
        · exact le_rfl
      · exact Finset.inf'_le _ (mem_univ _)
  obtain ⟨hval, huniq, -⟩ := h.2.2.1 _ hS hmin
  exact ⟨hmin, hval, huniq⟩

-- The reference `(1/2, 1/2, 0)` on three responses.
private noncomputable def ref : PMF (Fin 3) :=
  PMF.ofFintype ![2⁻¹, 2⁻¹, 0] (by simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])

-- Two opposite rewards on the three responses.
private def opp : Fin 2 → Unit × Fin 3 → ℝ :=
  ![fun p ↦ ![1, -1, 100] p.2, fun p ↦ ![-1, 1, -100] p.2]

/-- Two opposite rewards, and a response that the reference never gives: the weights `(1/2, 1/2)`
minimize the log-partition function, its minimum is `0`, the reference has worst-case value `0`
and is the only distribution with this value, and the point mass at the third response has the
value `-∞`. -/
example {β : ℝ} (hβ : 0 < β) :
    let W : PMF (Fin 3) → EReal := fun δ ↦
      univ.inf' univ_nonempty fun j ↦ promptObjective (opp j) (fun _ ↦ ref) β () δ
    let mix : (Fin 2 → ℝ) → Unit × Fin 3 → ℝ := fun l p ↦ ∑ j, l j * opp j p
    let F : (Fin 2 → ℝ) → ℝ := fun l ↦
      β * Real.log (partitionFunction (mix l) (fun _ ↦ ref) β ())
    IsMinOn F (simplex 2) (fun _ ↦ 1 / 2) ∧ F (fun _ ↦ 1 / 2) = 0 ∧ W ref = 0 ∧
      (∀ δ, W δ = 0 → δ = ref) ∧ W (PMF.pure 2) = ⊥ := by
  intro W mix F
  have h := ensemble_maxMin_eq_minMax opp (fun _ ↦ ref) hβ ()
  have hS : (fun _ ↦ 1 / 2 : Fin 2 → ℝ) ∈ simplex 2 :=
    ⟨fun j ↦ by norm_num, by norm_num⟩
  have hmix : mix (fun _ ↦ 1 / 2) = fun _ ↦ 0 := by
    funext p
    rcases p with ⟨_, b⟩
    fin_cases b <;> simp [mix, opp, Fin.sum_univ_two]
  have href : (ref 0).toReal = 1 / 2 ∧ (ref 1).toReal = 1 / 2 ∧ (ref 2).toReal = 0 := by
    simp [ref, PMF.ofFintype_apply]
  have hZ : partitionFunction (mix (fun _ ↦ 1 / 2)) (fun _ ↦ ref) β () = 1 := by
    rw [hmix]
    simp only [partitionFunction, zero_div, Real.exp_zero, mul_one, Fin.sum_univ_three, href]
    norm_num
  have hF : F (fun _ ↦ 1 / 2) = 0 := by simp only [F, hZ, Real.log_one, mul_zero]
  have hpol : optimalPolicy (mix (fun _ ↦ 1 / 2)) (fun _ ↦ ref) β () = ref := by
    ext y
    have h1 : (optimalPolicy (mix (fun _ ↦ 1 / 2)) (fun _ ↦ ref) β () y).toReal =
        (ref y).toReal := by
      rw [optimalPolicy_toReal, hZ, hmix]
      simp
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ y),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top ref y), h1]
  have hmin : IsMinOn F (simplex 2) (fun _ ↦ 1 / 2) := by
    refine h.2.2.2 _ hS fun j _ ↦ ?_
    have hE : ∀ i, ∑ y, (optimalPolicy (mix (fun _ ↦ 1 / 2)) (fun _ ↦ ref) β () y).toReal *
        opp i ((), y) = 0 := fun i ↦ by
      rw [hpol, Fin.sum_univ_three, href.1, href.2.1, href.2.2]
      fin_cases i <;> simp [opp]
    have hE' : ∀ i, ∑ y, (optimalPolicy (fun p ↦ ∑ j, 1 / 2 * opp j p) (fun _ ↦ ref) β ()
        y).toReal * opp i ((), y) = 0 := hE
    beta_reduce
    simp only [hE', Finset.inf'_const]
  obtain ⟨hval, huniq, -⟩ := h.2.2.1 _ hS hmin
  have hval' : W (optimalPolicy (mix (fun _ ↦ 1 / 2)) (fun _ ↦ ref) β ()) =
      ((F (fun _ ↦ 1 / 2) : ℝ) : EReal) := hval
  rw [hpol, hF, EReal.coe_zero] at hval'
  refine ⟨hmin, hF, hval', fun δ hδ ↦ ?_, ?_⟩
  · rw [← hpol]
    refine huniq δ ?_
    change W δ = ((F (fun _ ↦ 1 / 2) : ℝ) : EReal)
    rw [hF, hδ, EReal.coe_zero]
  · refine le_bot_iff.1 ((Finset.inf'_le _ (mem_univ 0)).trans ?_)
    refine ((promptObjective_eq_bot_iff _ _ hβ () (PMF.pure 2)).2 fun hac ↦ ?_).le
    have h2 := PMF.toMeasure_absolutelyContinuous_iff.1 hac
      (show (2 : Fin 3) ∈ (PMF.pure 2).support by simp)
    exact (PMF.mem_support_iff _ _).1 h2 (by simp [ref, PMF.ofFintype_apply])

end CSLibExtTest.MachineLearning.KLRegularizedRewardEnsemble

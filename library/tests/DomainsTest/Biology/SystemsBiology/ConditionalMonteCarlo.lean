/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.SystemsBiology.ConditionalMonteCarlo
import Mathlib.Probability.UniformOn

/-!
# Tests for the conditional Monte Carlo estimator

The groups of the canonical product space, where each group is drawn from the law of a group of
continuations and the groups are independent coordinates, satisfy the hypotheses of the integrated
mean squared error theorem, for $n, m \ge 1$. For the scheme on `Bool` that stays at `true` the two
continuations always agree, so the coalescence probability is $1$, and the integrated mean squared
error is $0$. For the scheme on `Bool` that is at `true` at the split time and then ends in a
uniformly random state, the coalescence probability is $1 / 2$, $\sum_x p(x)^2 = 1 / 2$, and the
integrated mean squared error is $1 / (2 n m)$.
-/

namespace DomainsTest.Biology.SystemsBiology.ConditionalMonteCarlo

open MeasureTheory ProbabilityTheory Domains.Biology.SystemsBiology.ConditionalMonteCarlo

-- The scheme on `Bool` that starts at `true` and stays where it is.
noncomputable def C₀ : SplitPathScheme Bool where
  prefixLaw := Measure.dirac true
  transition y := Measure.dirac y
  isProbabilityMeasure_prefixLaw := inferInstance
  isProbabilityMeasure_transition _ := inferInstance

-- Two continuations of one path always end in the same state.
theorem coalescenceProb_C₀ : C₀.coalescenceProb = 1 := by
  rw [SplitPathScheme.coalescenceProb_eq, C₀]
  simp [lintegral_dirac]

-- The law at the final time is the point mass at `true`.
theorem sum_sq_marginal_C₀ : ∑' x, C₀.marginal.real {x} ^ 2 = 1 := by
  simp [measureReal_def, SplitPathScheme.marginal_apply, C₀, lintegral_dirac]

-- On the canonical product space the groups are independent with the group law, so the
-- integrated mean squared error theorem applies; for this scheme the error is `0`.
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∫ ω, ∑' x, (estimator (fun i ↦ ω i) x - C₀.marginal.real {x}) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ C₀.groupLaw m) = 0 := by
  rw [C₀.integral_tsum_sq_estimator_sub hn hm
    (X := fun (i : Fin n) (ω : Fin n → Fin m → Bool) ↦ ω i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ (measurePreserving_eval _ i).map_eq)
    (iIndepFun_pi (X := fun _ (z : Fin m → Bool) ↦ z) fun _ ↦ measurable_id.aemeasurable),
    coalescenceProb_C₀, sum_sq_marginal_C₀]
  ring

/-- The scheme on `Bool` that is at `true` at the split time and then ends in a uniformly random
state. -/
noncomputable def C₁ : SplitPathScheme Bool where
  prefixLaw := Measure.dirac true
  transition _ := uniformOn Set.univ
  isProbabilityMeasure_prefixLaw := inferInstance
  isProbabilityMeasure_transition _ := inferInstance

-- Each final state has probability `1 / 2`.
theorem transition_C₁_singleton (y x : Bool) : C₁.transition y {x} = 2⁻¹ := by
  change uniformOn Set.univ {x} = 2⁻¹
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool]
  simp

-- Two continuations of one path agree with probability `1 / 2`.
theorem coalescenceProb_C₁ : C₁.coalescenceProb = 1 / 2 := by
  rw [SplitPathScheme.coalescenceProb_eq]
  simp only [transition_C₁_singleton, tsum_fintype, Fintype.sum_bool, lintegral_const,
    measure_univ, mul_one]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_inv]
  norm_num

-- The law at the final time is uniform on `Bool`.
theorem sum_sq_marginal_C₁ : ∑' x, C₁.marginal.real {x} ^ 2 = 1 / 2 := by
  simp only [measureReal_def, SplitPathScheme.marginal_apply, transition_C₁_singleton,
    lintegral_const, measure_univ, mul_one, tsum_fintype, Fintype.sum_bool]
  simp [ENNReal.toReal_inv]
  norm_num

-- With a genuinely random final state, the integrated mean squared error is `1 / (2 n m)`.
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∫ ω, ∑' x, (estimator (fun i ↦ ω i) x - C₁.marginal.real {x}) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ C₁.groupLaw m) = 1 / (2 * n * m) := by
  rw [C₁.integral_tsum_sq_estimator_sub hn hm
    (X := fun (i : Fin n) (ω : Fin n → Fin m → Bool) ↦ ω i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ (measurePreserving_eval _ i).map_eq)
    (iIndepFun_pi (X := fun _ (z : Fin m → Bool) ↦ z) fun _ ↦ measurable_id.aemeasurable),
    coalescenceProb_C₁, sum_sq_marginal_C₁]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

-- The estimator is unbiased on the canonical product space.
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (x : Bool) :
    ∫ ω, estimator (fun i ↦ ω i) x ∂(Measure.pi fun _ : Fin n ↦ C₀.groupLaw m) =
      C₀.marginal.real {x} :=
  C₀.integral_estimator hn hm (X := fun (i : Fin n) (ω : Fin n → Fin m → Bool) ↦ ω i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ (measurePreserving_eval _ i).map_eq) x

end DomainsTest.Biology.SystemsBiology.ConditionalMonteCarlo

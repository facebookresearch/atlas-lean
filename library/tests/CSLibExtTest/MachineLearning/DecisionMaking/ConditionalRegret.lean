/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DecisionMaking.ConditionalRegret
import CSLibExtTest.MachineLearning.DecisionMaking.StructuredObservations

/-!
# Tests for history-conditional regret and observation laws

The two Bernoulli arms have means one quarter and three quarters. A learner that repeats
its first decision incurs a different second-round gap on the two branches.
-/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.DecisionMaking
open CSLibExtTest.MachineLearning.DecisionMaking.StructuredObservations

namespace CSLibExtTest.MachineLearning.DecisionMaking.ConditionalRegret

noncomputable def problem : RealizableProblem (Fin 2) Unit where
  models := {M}
  truth := ⟨M, rfl⟩
  bounded := by rintro ⟨m, hm⟩; change m = M at hm; subst m; exact hasBoundedMeans_M
  optimal _ := 1
  isOptimal := by rintro ⟨m, hm⟩; change m = M at hm; subst m; exact isOptimalDecision_one

noncomputable def repeatFirst (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    Learner (Fin 2) Unit where
  kernel
    | 0 => Kernel.const _ μ
    | _ + 1 => Kernel.deterministic (fun h => (h 0).1) (by fun_prop)
  isMarkovKernel_kernel t := by cases t <;> simp only <;> infer_instance

example : problem.conditionalRegret alwaysZero (T := 0) Fin.elim0 = 0 := by
  simp [RealizableProblem.conditionalRegret]

example (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    problem.conditionalRegret (repeatFirst μ) (T := 2) (fun _ => (0, 0, ())) -
    problem.conditionalRegret (repeatFirst μ) (T := 2) (fun _ => (1, 0, ())) = 1 / 2 := by
  simp only [RealizableProblem.conditionalRegret, Fin.sum_univ_two, problem, repeatFirst,
    Kernel.deterministic_apply, integral_dirac, meanReward_M]
  let g := ∫ a, (q 1 - q a) ∂μ
  change g + (q 1 - q 0) - (g + (q 1 - q 1)) = 1 / 2
  rw [add_sub_add_left_eq_sub]
  norm_num [q]

-- The general bandit construction restricts to the finite-arm one.
example : ofRewardKernel ν.armKernel = ofBandit ν := rfl

-- The context is sampled first and appears as the second coordinate of the output.
example (d x : ℝ) :
    (ofContextualBandit (Measure.dirac x) (fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)
      (Kernel.deterministic Prod.snd measurable_snd)).kernel d = Measure.dirac (d + x, x) := by
  ext s hs
  rw [ofContextualBandit, Kernel.swapRight_apply, Measure.map_apply measurable_swap hs,
    Kernel.compProd_apply (measurable_swap hs), Kernel.const_apply, lintegral_dirac,
    Kernel.comap_apply, Kernel.deterministic_apply, Measure.dirac_apply, Measure.dirac_apply]
  rfl

-- A one-stage episode records the initial state and action, but not the terminal state.
example (d x y : ℝ) :
    (ofEpisodicMDP (H := 1) (Measure.dirac x)
      (fun _ => Kernel.deterministic (fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop))
      (fun _ => Kernel.deterministic Prod.snd measurable_snd)
      (fun _ => Kernel.const _ (Measure.dirac y))).kernel d =
    Measure.dirac (d + x, fun _ => (x, d + x, d + x)) := by
  have ha : (((Kernel.const ℝ (Measure.dirac x)).map
      (fun z => ((Fin.elim0 : Fin 0 → ℝ × ℝ × ℝ), z))) ⊗ₖ
      (Kernel.deterministic (fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)).comap
        (fun q => (q.1, q.2.2)) (by fun_prop)) d = Measure.dirac ((Fin.elim0, x), d + x) := by
    ext s hs
    rw [Kernel.compProd_apply hs, Kernel.map_apply _ (by fun_prop), Kernel.const_apply,
      Measure.map_dirac' (by fun_prop), lintegral_dirac, Kernel.comap_apply,
      Kernel.deterministic_apply, Measure.dirac_apply, Measure.dirac_apply]
    rfl
  ext s hs
  simp only [ofEpisodicMDP, episodePrefix, Fin.snoc_zero, Fin.sum_univ_one]
  rw [Kernel.map_apply' _ (by fun_prop) _ hs, Kernel.map_apply' _ (by fun_prop) _
    (show MeasurableSet (_ ⁻¹' s) from (by fun_prop : Measurable _) hs),
    Kernel.compProd_apply (by measurability), ha, lintegral_dirac, Kernel.comap_apply,
    Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod_dirac,
    Measure.dirac_apply, Measure.dirac_apply]
  rfl

end CSLibExtTest.MachineLearning.DecisionMaking.ConditionalRegret

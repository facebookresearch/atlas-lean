/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.WitnessRankKernel

/-!
# Tests for the measurable-kernel witness rank model

The test models have one context `()`, one action `()`, initial law and transitions the Dirac mass
at `()`, and reward law the Dirac mass at a real `r`.

* The initial accumulated-reward law is the Dirac mass at `((), 0)`.
* The one-step law is the Dirac mass at `(r, ())`, and the witnessed law at stage `0` is the Dirac
  mass at `((), (), r, ())`, whichever model generates the contexts.
* For the true model with reward `0`, the candidate with reward `1` and the test that reads off the
  reward, the witnessed misfit is `1 - 0 = 1`: the candidate integral minus the true one, so
  positive here.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.Tests

open MeasureTheory ProbabilityTheory

/-- The model on one context and one action whose reward law is the Dirac mass at `r`. -/
noncomputable def diracModel (r : ℝ) : Model Unit Unit where
  init := Measure.dirac ()
  init_probability := inferInstance
  reward := Kernel.const _ (Measure.dirac r)
  reward_markov := inferInstance
  transition := Kernel.const _ (Measure.dirac ())
  transition_markov := inferInstance

/-- The policy that plays the only action. -/
def unitPolicy : Unit → Unit := fun _ => ()

example (r : ℝ) :
    accumulatedRewardLaw (diracModel r) unitPolicy 0 = Measure.dirac ((), (0 : ℝ)) := by
  simp only [accumulatedRewardLaw, diracModel]
  exact Measure.map_dirac' (by fun_prop) _

theorem stepLaw_diracModel (r : ℝ) :
    stepLaw (diracModel r) () () = Measure.dirac (r, ()) := by
  simp only [stepLaw, diracModel, Kernel.prod_apply, Kernel.const_apply]
  exact Measure.dirac_prod_dirac

theorem witnessedLaw_diracModel (s r : ℝ) :
    witnessedLaw (diracModel s) unitPolicy unitPolicy (diracModel r) 0 =
      Measure.dirac ((), (), r, ()) := by
  simp only [witnessedLaw, contextLaw]
  change (Measure.dirac ()).bind _ = _
  rw [Measure.dirac_bind Subsingleton.measurable]
  simp only [unitPolicy, stepLaw_diracModel]
  exact Measure.map_dirac' (by fun_prop) _

/-- The test that reads off the reward. -/
def rewardTest : Unit × Unit × ℝ × Unit → ℝ := fun z => z.2.2.1

example :
    witnessedMisfit (diracModel 0) unitPolicy unitPolicy (diracModel 1) 0 {rewardTest} = 1 := by
  simp only [witnessedMisfit, Set.mem_singleton_iff, iSup_iSup_eq_left, witnessedLaw_diracModel,
    integral_dirac, rewardTest]
  norm_num

example :
    0 < witnessedMisfit (diracModel 0) unitPolicy unitPolicy (diracModel 1) 0 {rewardTest} := by
  simp only [witnessedMisfit, Set.mem_singleton_iff, iSup_iSup_eq_left, witnessedLaw_diracModel,
    integral_dirac, rewardTest]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.WitnessRank.Tests

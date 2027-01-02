/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.ReservoirModel

/-!
# Tests for the infinitely many-armed bandit with a reservoir of arms

* The strategy that always plays arm $0$ and the strategy that always plays a new arm are
  deterministic strategies.
* The reservoir whose every arm pays $1/2$: the mean of its arm is $1/2$ and its arms have the
  product law of Dirac masses.
* Under the mean-reward assumption the regret of the strategy that always plays a new arm lies in
  $[0, n \mu^*]$ almost surely.
* After one round of the strategy that always plays arm $0$, the arms played are $\{0\}$.

The third example assumes the mean-reward assumption; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ReservoirModelTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit.ManyArmed

-- The strategy that always plays arm `0`.
private noncomputable def alwaysFirst : Strategy Unit where
  choose _ _ _ := 0
  measurable_choose _ := measurable_const
  choose_le _ _ _ := Nat.zero_le _

-- The strategy that always plays a new arm.
private noncomputable def alwaysNew : Strategy Unit where
  choose _ _ h := numArms h
  measurable_choose t := by
    have h1 : Measurable fun q : Fin t → ℕ ↦ (Finset.univ.image q).card := measurable_of_countable _
    exact h1.comp (measurable_pi_iff.2 fun j ↦ measurable_fst.comp
      ((measurable_pi_apply j).comp measurable_snd))
  choose_le _ _ _ := le_rfl

-- The law of rewards `1/2`.
private noncomputable def half : ProbabilityMeasure ℝ := ⟨Measure.dirac (1 / 2), inferInstance⟩

-- The reservoir whose every arm pays `1/2`.
private noncomputable def halfReservoir : Reservoir where
  law := Measure.dirac half
  ae_apply_Icc := by
    have hm : MeasurableSet {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) (Set.Icc 0 1) = 1} :=
      (Measure.measurable_coe measurableSet_Icc).comp measurable_subtype_coe
        (measurableSet_singleton 1)
    refine (ae_dirac_iff hm).2 ?_
    change Measure.dirac (1 / 2 : ℝ) (Set.Icc 0 1) = 1
    rw [Measure.dirac_apply_of_mem (by norm_num)]

/-- The arm of the reservoir pays $1/2$ on average. -/
example : lawMean half = 1 / 2 := by
  change ∫ x, x ∂(Measure.dirac (1 / 2 : ℝ)) = 1 / 2
  rw [integral_dirac]

/-- The arms of the reservoir have the product law of Dirac masses. -/
example : (armsStacksLaw halfReservoir).map Prod.fst =
    Measure.infinitePi fun _ : ℕ ↦ Measure.dirac half :=
  map_fst_armsStacksLaw halfReservoir

/-- The strategy that always plays a new arm has regret in $[0, n \mu^*]$ almost surely. -/
example {ρ : Reservoir} {μstar β : ℝ} (h : MeanRewardAssumption ρ μstar β) (n : ℕ) :
    ∀ᵐ ω ∂experimentLaw ρ (Measure.dirac ()),
      regret μstar alwaysNew ω.1 ω.2.1 ω.2.2 n ∈ Set.Icc 0 (n * μstar) :=
  ae_regret_mem_Icc h alwaysNew _ n

/-- The strategy that always plays arm $0$ plays only arm $0$: after one round the arms played are
$\{0\}$. -/
example (x : ℕ × ℕ → ℝ) :
    Finset.univ.image (fun j ↦ (history alwaysFirst () x 1 j).1) = Finset.range 1 := by
  rw [image_history]
  congr 1

end CSLibExtTest.MachineLearning.Bandit.ReservoirModelTests

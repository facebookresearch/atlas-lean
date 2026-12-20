/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests
import Mathlib.Probability.Distributions.Bernoulli

open Cslib.MachineLearning.Bandit MeasureTheory
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.StoppedChangeOfMeasureTests

-- A stop before the first pull charges no arm, even on a path that always selects it.
example {k : ℕ} [NeZero k] (a : Fin k) (ω : Trajectory k) :
    stoppedPullCount (fun _ ↦ 0) a ω = 0 := by
  rw [stoppedPullCount_of_eq (n := 0) rfl, pullCount_eq_sum]; simp

-- Stopping after observing the first reward, or continuing for exactly one more round.
example (ω : Trajectory 1) :
    stoppedPullCount (fun w ↦ if (w 0).2 ≤ 0 then 1 else 2) 0 ω =
      if (ω 0).2 ≤ 0 then 1 else 2 := by
  split_ifs with h
  · rw [stoppedPullCount_of_eq (n := 1) (by simp [h]), pullCount_eq_sum]
    simp [Subsingleton.elim ((ω 0).1) 0, Trajectory.prefix]
  · rw [stoppedPullCount_of_eq (n := 2) (by simp [h]), pullCount_eq_sum]
    simp [Fin.sum_univ_two, Trajectory.prefix, Subsingleton.elim ((ω 0).1) 0,
      Subsingleton.elim ((ω 1).1) 0]

-- The first reward decides whether a second observation is taken. The stopping event itself
-- is measurable at the random horizon, not just at the deterministic cap of two.
private noncomputable def testBern (p : unitInterval) : StochasticBandit 2 where
  law _ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  isProbabilityMeasure_law _ := inferInstance

example :
    let ν := testBern ⟨1 / 4, by constructor <;> norm_num⟩
    let ν' := testBern ⟨3 / 4, by constructor <;> norm_num⟩
    let π := constPolicy (0 : Fin 2)
    let τ : Trajectory 2 → WithTop ℕ := fun w ↦ if (w 0).2 ≤ 0 then 1 else 2
    let E := {w | τ w = 1}
    MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨(trajectoryLaw ν π).real E, by simp⟩ ⟨(trajectoryLaw ν' π).real E, by simp⟩ ≤
      ∑ a, (∫⁻ w, stoppedPullCount τ a w ∂trajectoryLaw ν π) *
        InformationTheory.klDiv (ν.law a) (ν'.law a) := by
  classical
  intro ν ν' π τ E
  let s : Set (Trajectory 2) := {w | (w 0).2 ≤ 0}
  have hs : MeasurableSet[observationFiltration 2 1] s :=
    ⟨{h : History 2 1 | (h 0).2 ≤ 0}, measurableSet_le (measurable_pi_apply 0).snd
      measurable_const, rfl⟩
  have ht : IsStoppingTime (observationFiltration 2) τ := by
    have eq : τ = s.piecewise (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) := by
      funext w; by_cases h : (w 0).2 ≤ 0 <;> simp [τ, s, Set.piecewise, h]
    rw [eq]
    exact isStoppingTime_piecewise_const (show 1 ≤ (2 : ℕ) by decide) hs
  apply binaryRelativeEntropy_le_stoppedPullCount_of_bounded ν ν' π ht (n := 2)
  · intro ω; dsimp [τ]; split <;> norm_num
  · exact ht.measurableSet_eq' 1

-- Positive-length prefix and its second reward. A preimage test checks the same measurable map
-- used by the prefix laws, not just that its type exists.
example : Measurable fun w : Trajectory 2 ↦ (Trajectory.prefix 2 w (1 : Fin 2)).2 :=
  (measurable_pi_apply (1 : Fin 2)).snd.comp (Trajectory.measurable_prefix 2)

example : ∃ P : Measure (Trajectory 2),
    P.map (Trajectory.prefix 2) = canonicalLaw (diracBandit ![3, 5]) (constPolicy 1) 2 := by
  obtain ⟨P,hP⟩ := exists_trajectoryLaw (diracBandit ![3, 5]) (constPolicy 1)
  exact ⟨P,hP 2⟩

example : (trajectoryLaw (diracBandit ![3, 5]) (constPolicy 1)) Set.univ = 1 :=
  measure_univ

example : (trajectoryLaw (diracBandit ![3, 5]) (constPolicy 1)).map (Trajectory.prefix 3) =
    canonicalLaw (diracBandit ![3, 5]) (constPolicy 1) 3 :=
  map_prefix_trajectoryLaw _ _ _

-- For a fixed, nonzero reward experiment, all finite observed laws identify the same process
-- even if the infinite law was obtained only by existence.
example : ∃ P : Measure (Trajectory 2),
    (∀ n, P.map (Trajectory.prefix n) = canonicalLaw (diracBandit ![3, 5]) (constPolicy 1) n) ∧
    P = trajectoryLaw (diracBandit ![3, 5]) (constPolicy 1) := by
  let ν := diracBandit ![3, 5]
  let π := constPolicy (1 : Fin 2)
  obtain ⟨P, hp⟩ := exists_trajectoryLaw ν π
  have mp : P Set.univ = 1 := by
    have h0 := congrArg (fun m : Measure (History 2 0) ↦ m Set.univ) (hp 0)
    simpa only [Measure.map_apply (Trajectory.measurable_prefix _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h0
  have : IsProbabilityMeasure P := ⟨mp⟩
  exact ⟨P, hp, trajectoryLaw_unique ν π P hp⟩

-- Stop after the first observation; its threshold event separates these concrete deterministic
-- environments. Exercise both versions of change of measure with a genuinely observed event.
example :
    let P := trajectoryLaw (diracBandit ![0, 1]) (constPolicy 0)
    let Q := trajectoryLaw (diracBandit ![1, 0]) (constPolicy 0)
    let E := {w : Trajectory 2 | (w 0).2 ≤ 0}
    let cost := ∑ a, (∫⁻ w, stoppedPullCount (fun _ ↦ 1) a w ∂P) *
      InformationTheory.klDiv ((diracBandit ![0, 1]).law a) ((diracBandit ![1, 0]).law a)
    let d := MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨P.real E, by simp [P]⟩ ⟨Q.real E, by simp [Q]⟩
    d ≤ cost := by
  intro P Q E cost d
  let ht := isStoppingTime_const (observationFiltration 2) 1
  have hE : MeasurableSet[ht.measurableSpace] E := by
    rw [IsStoppingTime.measurableSpace_const]
    exact ⟨{h : History 2 1 | (h 0).2 ≤ 0},
      measurableSet_le (measurable_pi_apply 0).snd measurable_const, rfl⟩
  exact binaryRelativeEntropy_le_stoppedPullCount _ _ _ ht
    (ae_of_all _ fun _ ↦ WithTop.coe_ne_top) (ae_of_all _ fun _ ↦ WithTop.coe_ne_top) hE

end CSLibExtTest.MachineLearning.Bandit.StoppedChangeOfMeasureTests

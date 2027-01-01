/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KnowsWhatItKnows
import Mathlib.Tactic.Linarith

/-!
# Tests for never-wrong learners that may abstain

* Three singletons: every deterministic learner that is never wrong abstains twice on some target
  and two inputs.
* Three singletons: the version-space learner abstains at most twice, and exactly twice on the
  target at the last point with the inputs $0$ and $1$.
* $3$ thresholds on $2$ points: splitting depth $2$, and the halving algorithm makes at most one
  mistake.
* On two points: a learner that always abstains is never wrong and abstains at every input.
* On two points: a class with one hypothesis has splitting depth $0$, and the empty class too.
-/

namespace CSLibExtTest.MachineLearning.KnowsWhatItKnows

open Finset Cslib.MachineLearning.KnowsWhatItKnows Cslib.MachineLearning.OnlineClassification
  Cslib.MachineLearning.Halving

/-- **On the $3$ singletons on $3$ points, every deterministic learner that is never wrong abstains
twice on some target and some list of two inputs.** -/
theorem three_singletons_forced {L : Learner (Fin 3)} (hL : IsNeverWrong L (singletons 3)) :
    ∃ c ∈ singletons 3, ∃ xs : List (Fin 3), xs.length = 2 ∧ abstentions L c [] xs = 2 := by
  have hD := (splitDepth_singletons (n := 3) (by norm_num)).1
  have hne : (singletons 3).Nonempty := ⟨_, mem_image.2 ⟨0, mem_univ _, rfl⟩⟩
  simpa [hD] using exists_abstentions_eq_splitDepth hne hL

/-- **On the $3$ singletons on $3$ points, the version-space learner abstains twice on the target
at the last point with the inputs $0$ and $1$, the most that it abstains on any target and list of
inputs.** -/
theorem three_singletons_vsLearner :
    abstentions (vsLearner (singletons 3)) (fun i => decide (i = 2)) [] [0, 1] = 2 ∧
    ∀ c ∈ singletons 3, ∀ xs : List (Fin 3),
      abstentions (vsLearner (singletons 3)) c [] xs ≤ 2 := by
  refine ⟨by decide, fun c hc xs => ?_⟩
  have h := (vsLearner_spec (singletons 3)).2.1 c hc xs
  rwa [(splitDepth_singletons (n := 3) (by norm_num)).1] at h

/-- **The $3$ thresholds on $2$ points have splitting depth $2$, and the halving algorithm makes at
most one mistake on every list of examples labeled by a threshold.** -/
theorem two_point_thresholds :
    splitDepth (thresholds 2) = 2 ∧
    ∀ S : List (Fin 2 × Bool), (∃ c ∈ thresholds 2, ∀ e ∈ S, c e.1 = e.2) →
      mistakes (halvingPredict (thresholds 2)) S ≤ 1 := by
  refine ⟨(splitDepth_thresholds 2).1, fun S hS => ?_⟩
  have h := (splitDepth_thresholds 2).2 S hS
  by_contra hlt
  have : 2 ^ 2 ≤ 2 ^ mistakes (halvingPredict (thresholds 2)) S :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **A learner that always abstains is never wrong on every class of maps on two points, and
abstains at every input.** -/
theorem always_abstain (C : Finset (Fin 2 → Bool)) (c : Fin 2 → Bool) (xs : List (Fin 2)) :
    IsNeverWrong (fun _ _ => none) C ∧ abstentions (fun _ _ => none) c [] xs = xs.length := by
  have hw : ∀ (seen : List (Fin 2 × Bool)) (xs : List (Fin 2)) (d : Fin 2 → Bool),
      wrongAnswers (fun _ _ => none) d seen xs = 0 := by
    intro seen xs d
    induction xs generalizing seen with
    | nil => rfl
    | cons x xs ih => simp [wrongAnswers, ih]
  have ha : ∀ (seen : List (Fin 2 × Bool)) (xs : List (Fin 2)),
      abstentions (fun _ _ => none) c seen xs = xs.length := by
    intro seen xs
    induction xs generalizing seen with
    | nil => rfl
    | cons x xs ih => simp [abstentions, ih]
  exact ⟨fun d _ xs => hw [] xs d, ha [] xs⟩

/-- **A class with one hypothesis on two points has splitting depth $0$, and so does the empty
class.** -/
theorem one_hypothesis (c : Fin 2 → Bool) :
    splitDepth ({c} : Finset (Fin 2 → Bool)) = 0 ∧ splitDepth (∅ : Finset (Fin 2 → Bool)) = 0 := by
  have h1 := (vsLearner_spec ({c} : Finset (Fin 2 → Bool))).2.2.2
  have h2 := (vsLearner_spec (∅ : Finset (Fin 2 → Bool))).2.2.2
  simp at h1 h2
  exact ⟨h1, h2⟩

end CSLibExtTest.MachineLearning.KnowsWhatItKnows

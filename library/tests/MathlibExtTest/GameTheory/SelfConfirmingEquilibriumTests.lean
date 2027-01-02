/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfConfirmingEquilibrium
import Mathlib.Tactic

/-! Examples for self-confirming equilibrium in the horse-shaped game.

Every hypothesis of the theorems used is proved:

* the profile in which players $0$ and $1$ go across and player $2$ chooses right gives each
  player the payoff $1$;
* with correct beliefs about player $2$, player $1$ would go down and earn $3$: the
  self-confirming profile needs the wrong belief that player $2$ chooses left;
* the profile in which player $0$ goes down, player $1$ goes across and player $2$ chooses left is
  a behavioral Nash equilibrium, hence self-confirming. -/

namespace MathlibExtTest.GameTheory.SelfConfirmingEquilibrium

open MathlibExt.GameTheory ExtensiveFormGame ExtensiveFormGame.Horse

noncomputable section

/-- The profile $(A, a, R)$ gives each player the payoff $1$. -/
example (j : Fin 3) : horse.expectedPayoff (horse.behaviorDistribution acrossProfile) j = 1 := by
  rw [expectedPayoff_horse]
  fin_cases j <;> simp [acrossProfile, PMF.pure_apply]

/-- With correct beliefs, player $1$ earns $3$ by going down. -/
example : horse.expectedPayoff
    (horse.behaviorDistribution (Function.update acrossProfile 1 fun _ => PMF.pure false)) 1 =
      3 := by
  rw [expectedPayoff_horse]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne]
  simp [acrossProfile, PMF.pure_apply]

/-- The profile in which player $0$ goes down, player $1$ goes across and player $2$ chooses
left. -/
def downProfile : ∀ j, BehaviorStrategy Act j := fun j _ => PMF.pure (decide (j ≠ 0))

/-- The profile $(D, a, L)$ is a behavioral Nash equilibrium, hence self-confirming. -/
example : horse.IsSelfConfirming downProfile := by
  refine IsBehavioralNash.isSelfConfirming fun i δ => ?_
  rw [expectedPayoff_horse, expectedPayoff_horse]
  fin_cases i
  · simp (disch := decide) only [Function.update_of_ne]
    have h := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (δ ())
    rw [Fintype.sum_bool] at h
    simp [downProfile, PMF.pure_apply]
    linarith [ENNReal.toReal_nonneg (a := δ () true)]
  · simp (disch := decide) only [Function.update_of_ne]
    simp [downProfile, PMF.pure_apply]
  · simp (disch := decide) only [Function.update_of_ne]
    simp [downProfile, PMF.pure_apply]
    have hδ : (δ () true).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (δ ()).coe_le_one true)
    linarith

end

end MathlibExtTest.GameTheory.SelfConfirmingEquilibrium

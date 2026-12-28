/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.BaselineFiniteMixtureDynamicDiscreteChoices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for the baseline finite mixture model of dynamic discrete choices

Through the specification of `baselineFiniteMixtureModel`:

* for any model with one period, the history law is the type mixture of the first-period law;
* a model with one type, one state and the action `1` chosen surely is baseline; its all-ones
  history of three periods has probability `1`, a history that chooses `0` has probability `0`,
  and summing its adjusted three-period law over the later actions gives `F* = 1`;
* a model whose transition never reaches some state is not baseline;
* the first two periods of a baseline model with three periods form a baseline model.
-/

open WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices

namespace DomainsTest.Economics.BaselineFiniteMixtureDynamicDiscreteChoices

noncomputable section

-- One type and one state; the action `1` is chosen surely in every period.
private def sureModel (T : ℕ) : ModelData Unit 1 T where
  weights := PMF.pure 0
  initial _ := PMF.pure (true, ())
  choice _ _ := PMF.pure true
  transition _ _ := PMF.pure ()

private theorem sureModel_mem (T : ℕ) (hT : 0 < T) :
    sureModel T ∈ (baselineFiniteMixtureModel Unit 1).models T := by
  rw [(baselineFiniteMixtureModel Unit 1).models_iff]
  exact ⟨one_pos, hT, fun m => by simp [sureModel, Subsingleton.elim m 0],
    fun t _ past x => by simp [sureModel], fun _ => PMF.pure (), fun _ _ _ => rfl⟩

-- With one period, the history law is the type mixture of the first-period law.
example {X : Type*} {M : ℕ} (q : ModelData X M 1) (o : Bool × X) :
    (baselineFiniteMixtureModel X M).historyProbability 1 one_pos q ![o] =
      ∑ m, (q.weights m).toReal * (q.initial m o).toReal := by
  rw [(baselineFiniteMixtureModel X M).historyProbability_eq]
  simp [transitionFactor, choiceFactor]

-- The model with a sure choice is baseline.
example : sureModel 3 ∈ (baselineFiniteMixtureModel Unit 1).models 3 :=
  sureModel_mem 3 (by decide)

-- Its all-ones history of three periods has probability `1`.
example : (baselineFiniteMixtureModel Unit 1).historyProbability 3 (by decide) (sureModel 3)
    ![(true, ()), (true, ()), (true, ())] = 1 := by
  rw [(baselineFiniteMixtureModel Unit 1).historyProbability_eq]
  simp [sureModel, transitionFactor, choiceFactor, Fin.prod_univ_three]

-- A history that chooses `0` has probability `0`.
example : (baselineFiniteMixtureModel Unit 1).historyProbability 2 (by decide) (sureModel 2)
    ![(true, ()), (false, ())] = 0 := by
  rw [(baselineFiniteMixtureModel Unit 1).historyProbability_eq]
  simp [sureModel, transitionFactor, choiceFactor, Fin.prod_univ_two]

-- Summing its adjusted three-period law over the later actions gives `F* = 1`.
example : ∑ a : Bool, ∑ b : Bool, (baselineFiniteMixtureModel Unit 1).adjustedProbability 3
    (by decide) (sureModel 3) ![(true, ()), (a, ()), (b, ())] = 1 := by
  rw [← (baselineFiniteMixtureModel Unit 1).FStar_marginal _ (sureModel_mem 3 (by decide)),
    (baselineFiniteMixtureModel Unit 1).FStar_eq]
  simp [sureModel, (baselineFiniteMixtureModel Unit 1).lambdaStar_eq]

-- One type; the transition always moves to the state `true`.
private def stuckModel : ModelData Bool 1 2 where
  weights := PMF.pure 0
  initial _ := PMF.pure (true, true)
  choice _ _ := PMF.pure true
  transition _ _ := PMF.pure true

-- A transition that never reaches the state `false` is not baseline.
example : stuckModel ∉ (baselineFiniteMixtureModel Bool 1).models 2 := by
  rw [(baselineFiniteMixtureModel Bool 1).models_iff]
  rintro ⟨-, -, -, hpos, -⟩
  have h := hpos 1 one_pos (fun _ => (true, true)) false
  simp [stuckModel] at h

-- The first two periods of a baseline model with three periods form a baseline model.
example {X : Type*} {M : ℕ} (q : ModelData X M 3) (hq : IsBaseline X M 3 q) :
    IsBaseline X M 2 (truncateModel X M 3 2 (by decide) q) :=
  isBaseline_truncateModel (by decide) (by decide) q hq

end

end DomainsTest.Economics.BaselineFiniteMixtureDynamicDiscreteChoices

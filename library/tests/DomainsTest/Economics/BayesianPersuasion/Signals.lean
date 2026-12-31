/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.BayesianPersuasion.Signals
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Tests for the model of Bayesian persuasion with signals

Two states with the uniform prior, the actions of the unit interval, and zero utilities for both
players, so that every action is a best response to every belief.

* The model exists.
* After the only realization of a signal with one realization, the posterior is the prior.
* Every signal has gain $0$.

The example is explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace DomainsTest.Economics.BayesianPersuasion.Signals

open WantedExt.Economics.BayesianPersuasionWithSignalsWanted

-- The uniform prior on two states.
private noncomputable def prior : Belief (Fin 2) :=
  Convexity.StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by simp)

-- Zero utilities.
private def zero : unitInterval → Fin 2 → ℝ := fun _ _ => 0

-- The model for the uniform prior and zero utilities.
private noncomputable def model :
    BayesianPersuasionWithSignals (Fin 2) unitInterval prior zero zero :=
  bayesianPersuasionWithSignals (Fin 2) unitInterval prior (fun _ => by simp [prior]) zero zero
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ => ⟨prior, fun _ => by simp [expectedUtility, zero]⟩)

-- The signal with one realization.
private noncomputable abbrev uninformative : Signal (Fin 2) :=
  ⟨1, fun _ => Convexity.StdSimplex.ofWeights (fun _ => 1) (fun _ => zero_le_one) (by simp)⟩

example (ω : Fin 2) : (model.posterior uninformative 0).weights ω = prior.weights ω := by
  have hq : signalProbability (Fin 2) prior uninformative 0 = 1 := by
    simp [signalProbability, uninformative, prior]
  rw [model.posterior_eq uninformative 0 (by rw [hq]; norm_num) ω, hq]
  simp [uninformative]

example (π : Signal (Fin 2)) : model.gain π = 0 := by
  rw [model.gain_eq, model.value_eq, model.hatV_eq]
  simp [expectedUtility, zero]

end DomainsTest.Economics.BayesianPersuasion.Signals

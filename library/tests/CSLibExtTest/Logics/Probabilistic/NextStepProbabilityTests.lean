/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.NextStepProbability
import Mathlib.Probability.ProbabilityMassFunction.Monad

open Cslib.Probabilistic

-- A singleton target recovers the transition entry, even if that entry vanishes.
example {S AP : Type*} [Countable S] (D : DTMC S AP) (hfin : ∀ s, (D.transition s).support.Finite)
    (s t : S) : D.pathMeasure s {x | x.states 1 = t} = D.transition s t := by
  change D.pathMeasure s {x | x.states 1 ∈ ({t} : Set S)} = _
  rw [D.pathMeasure_next hfin, Finset.sum_eq_single t]
  · simp
  · intro u _ hut
    simp [hut]
  · intro ht
    have hz := ((D.transition s).apply_eq_zero_iff t).mpr (mt (hfin s).mem_toFinset.mpr ht)
    simp [hz]

-- On an infinite chain, start away from the designated state and test an infinite target.
example :
    let D : DTMC ℕ Empty := ⟨0, fun n ↦ PMF.pure (n + 1), fun _ ↦ ∅⟩
    D.pathMeasure 5 {x | x.states 1 ∈ Set.Ici 6} = 1 := by
  intro D
  have hfin : ∀ s, (D.transition s).support.Finite := by simp [D]
  have hs : (hfin 5).toFinset = {6} := by ext t; simp [D]
  rw [D.pathMeasure_next hfin, hs]
  simp [D]

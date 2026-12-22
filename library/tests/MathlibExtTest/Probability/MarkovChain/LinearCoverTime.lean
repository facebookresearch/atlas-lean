/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.LinearCoverTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open MathlibExt.Probability.LinearCoverTimeExponentiallyUnlikelyAMR99Problem0083Wanted

-- The walk of length zero covers a singleton, but there is no positive-length walk there.
example (G : SimpleGraph (Fin 1)) : coverProb G 0 0 = 1 := by
  have h (w : Fin (0 + 1) → Fin 1) : Function.Surjective w :=
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  simp [coverProb, h, Subsingleton.elim (α := Fin 1) _ 0]

example (G : SimpleGraph (Fin 1)) : coverProb G 0 1 = 0 := by
  have h (i j : Fin 1) : ¬ G.Adj i j := by rw [Subsingleton.elim i j]; simp
  simp [coverProb, h]

-- A uniform bound strictly below one cannot start at two vertices.
example : coverProb (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  classical
  unfold coverProb
  rw [Finset.sum_eq_single (fun i ↦ i)]
  · simp
    refine Eq.trans (congrArg Finset.card ?_) (Finset.card_singleton (1 : Fin 2))
    ext i; fin_cases i <;> simp
  · intro w hw ne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h1 : w 1 ≠ 0 := by simpa [hw.1] using (hw.2.1 0).ne.symm
    apply False.elim
    apply ne
    funext i
    fin_cases i
    · exact hw.1
    · exact Fin.eq_one_of_ne_zero _ h1
  · simp [Function.Surjective]

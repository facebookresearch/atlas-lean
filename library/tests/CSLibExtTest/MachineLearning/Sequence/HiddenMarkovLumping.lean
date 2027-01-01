/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sequence.HiddenMarkovLumping
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for lumping equivalent hidden states of a hidden Markov model -/

namespace CSLibExtTest.MachineLearning.Sequence.HiddenMarkovLumping

open Cslib.MachineLearning.Sequence.HiddenMarkov

/-- The classes `{0}` and `{1, 2}` of the states `0, 1, 2`, as the fibers of a map. -/
def cls : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The equivalence relation whose classes are the fibers of `cls`. -/
local instance rel : Setoid (Fin 3) := Setoid.ker cls

instance : DecidableRel (fun a b : Fin 3 => a ≈ b) := fun a b =>
  inferInstanceAs (Decidable (cls a = cls b))

/-- A model with natural-number weights in which the states `1` and `2` emit alike and send the
same total weight into each class. -/
def hmm : HMM (Fin 3) Bool ℕ where
  init := ![1, 2, 3]
  trans := ![![1, 2, 0], ![3, 1, 1], ![3, 0, 2]]
  emit s o := if s = 0 then (if o then 1 else 2) else (if o then 3 else 1)

theorem hmm_emit : ∀ s₁ s₂ : Fin 3, s₁ ≈ s₂ → ∀ o, hmm.emit s₁ o = hmm.emit s₂ o := by
  decide

theorem hmm_trans : ∀ s₁ s₂ : Fin 3, s₁ ≈ s₂ → ∀ s : Fin 3,
    ∑ u with u ≈ s, hmm.trans s₁ u = ∑ u with u ≈ s, hmm.trans s₂ u := by
  decide

/-- The observations `true, false, true, …`. -/
def obs (n : ℕ) : Bool := n % 2 == 0

-- The lumped weights: the class `{1, 2}` has initial weight `2 + 3`, and the weight of a
-- transition from it into `{0}` is the weight `3` of a transition from either of its states.
example : (hmm.lump rel hmm_emit hmm_trans).init (Quotient.mk rel 1) = 5 := by decide

example : (hmm.lump rel hmm_emit hmm_trans).trans (Quotient.mk rel 2) (Quotient.mk rel 0) = 3 := by
  decide

-- The likelihood of `true, false, true`, computed in the model on three states and in the lumped
-- model on two classes.
example : likelihood hmm obs 2 = 932 := by decide

example : likelihood (hmm.lump rel hmm_emit hmm_trans) obs 2 = 932 := by decide

example (t : ℕ) : likelihood hmm obs t = likelihood (hmm.lump rel hmm_emit hmm_trans) obs t :=
  likelihood_lump hmm rel hmm_emit hmm_trans obs t

/-- The same model with a smaller weight of the transition from `2` to `0`. -/
def hmmUnequal : HMM (Fin 3) Bool ℕ := { hmm with trans := ![![1, 2, 0], ![3, 1, 1], ![1, 0, 2]] }

-- The states `1` and `2` no longer send the same total weight into the class `{0}`.
example : ¬ ∀ s₁ s₂ : Fin 3, s₁ ≈ s₂ → ∀ s : Fin 3,
    ∑ u with u ≈ s, hmmUnequal.trans s₁ u = ∑ u with u ≈ s, hmmUnequal.trans s₂ u := by
  decide

/-- A model whose weights are probabilities, with the same classes: the states `1` and `2` emit
alike and send the same probability into each class. -/
noncomputable def hmmP : HMM (Fin 3) Bool ℝ where
  init := ![1 / 2, 1 / 4, 1 / 4]
  trans := ![![1 / 4, 1 / 4, 1 / 2], ![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2]]
  emit s o := if s = 0 then (if o then 1 / 3 else 2 / 3) else (if o then 3 / 4 else 1 / 4)

theorem hmmP_emit : ∀ s₁ s₂ : Fin 3, s₁ ≈ s₂ → ∀ o, hmmP.emit s₁ o = hmmP.emit s₂ o := by
  intro s₁ s₂ h o
  have h' : cls s₁ = cls s₂ := h
  fin_cases s₁ <;> fin_cases s₂ <;> simp_all [cls, hmmP]

theorem hmmP_trans : ∀ s₁ s₂ : Fin 3, s₁ ≈ s₂ → ∀ s : Fin 3,
    ∑ u with u ≈ s, hmmP.trans s₁ u = ∑ u with u ≈ s, hmmP.trans s₂ u := by
  intro s₁ s₂ h s
  have h' : cls s₁ = cls s₂ := h
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s <;>
    simp (config := { decide := true }) [Finset.sum_filter, Fin.sum_univ_three, hmmP, cls]
      at h' ⊢

-- The weights of `hmmP` are probabilities, so the page's form of the statement applies to it.
example (t : ℕ) :
    likelihood hmmP obs t = likelihood (hmmP.lump rel hmmP_emit hmmP_trans) obs t := by
  refine likelihood_lump_of_stochastic hmmP ⟨?_, ?_, ?_⟩ ?_ ?_ ?_ rel hmmP_emit hmmP_trans obs t
  · intro s; fin_cases s <;> norm_num [hmmP]
  · intro s s'; fin_cases s <;> fin_cases s' <;> norm_num [hmmP]
  · intro s o; fin_cases s <;> cases o <;> norm_num [hmmP]
  · norm_num [hmmP, Fin.sum_univ_three]
  · intro s; fin_cases s <;> norm_num [hmmP, Fin.sum_univ_three]
  · intro s; rw [tsum_fintype]; fin_cases s <;> norm_num [hmmP]

end CSLibExtTest.MachineLearning.Sequence.HiddenMarkovLumping

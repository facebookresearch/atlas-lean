/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.InteinFeedback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for intein feedback

A single plant species can be both input and output. The reference species carries negative
charge, the opposite sign to the usual orientation. The all-ones state is a steady solution.
-/

namespace Biology.InteinFeedback.Test

open Filter Topology
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNLLN

private def network : ReactionNetwork (Fin 1 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) where
  src
    | .inl _ => 0
    | .inr j => if j = 0 then Sum.elim 0 1 else Sum.elim 1 0
  prod
    | .inl i => Pi.single (.inr i) 1
    | .inr j => if j = 0 then Sum.elim 1 0 else 0

private noncomputable def rate : Fin 2 ⊕ Fin 2 → (Fin 1 ⊕ Fin 2 → ℝ) → ℝ
  | .inl i, x => if i = 0 then 1 else x (.inl 0)
  | .inr j, x => if j = 0 then x (.inr 0) * x (.inr 1) else x (.inl 0)

private theorem feedback : IsInteinFeedback id network rate ![0, 1] ![1, 0]
    ![-1, 1] ![1, 0] ![0, 1] where
  charge := by intro i; fin_cases i <;> norm_num
  reference_nonneg := by intro i; fin_cases i <;> norm_num
  sensing_nonneg := by intro i; fin_cases i <;> norm_num
  opposite := by norm_num [dotProduct, Fin.sum_univ_two]
  nonneg := by
    rintro (i | j) x hx
    · simp only [rate]; split <;> [exact zero_le_one; exact hx _]
    · simp only [rate]; split <;> [exact mul_nonneg (hx _) (hx _); exact hx _]
  source := by intro i; rfl
  product := by intro i; rfl
  rate := by intro i x _; fin_cases i <;> simp [rate, Fin.last]
  conserve := by intro j; fin_cases j <;> norm_num [dotProduct, Fin.sum_univ_two,
    reactionVector, network]
  ports := by
    intro j
    fin_cases j
    · right
      refine ⟨fun i hi => (hi (Fin.eq_zero i)).elim, ?_⟩
      intro x y _ _ h _
      simp [rate, h]
    · left
      refine ⟨fun i => by simp [reactionVector, network], ?_⟩
      intro x y _ _ h
      simp [rate, h]

example : IsSolution network rate (fun _ => 1) := by
  constructor
  rintro t _ (i | j)
  · fin_cases i
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two, rate, network, reactionVector,
      Pi.single_apply] using hasDerivAt_const t (1 : ℝ)
  · fin_cases j <;>
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two, rate, network, reactionVector,
        Pi.single_apply] using hasDerivAt_const t (1 : ℝ)

example {x : ℝ → Fin 1 ⊕ Fin 2 → ℝ} {y : Fin 1 ⊕ Fin 2 → ℝ}
    (hs : IsSolution network rate x) (hn : ∀ t, 0 ≤ t → 0 ≤ x t) (hy : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun t => x t (.inl 0)) atTop (𝓝 1) := by
  simpa [dotProduct, Fin.sum_univ_two, Fin.last] using
    ((deterministic_adaptation feedback hs hn).2 y hy).1

-- An output-insensitive controller cannot meet the strict sign condition.
example (c n : Fin 2 → ℕ) (q μ : Fin 2 → ℝ) : ¬ IsInteinFeedback id network rate c n q μ 0 := by
  intro h
  simpa using h.opposite

end Biology.InteinFeedback.Test

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DiagonalGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Sign and normalization checks for diagonal games -/

open Convexity Matrix
open MathlibExt.GameTheory.DiagonalGame MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExtTest.DiagonalGame

-- For a positive, a negative and a zero entry, the two forbidden coordinates differ;
-- these equivalences apply to all distributions, including mixtures with the zero action.
example (p q : StdSimplex ℝ (Fin 3)) : let d : Fin 3 → ℝ := ![1, -2, 0]
    matrixGameValue (diagonal d) = 0 ∧
    (IsMaximinStrategy (diagonal d) p ↔ p.weights 1 = 0) ∧
    (IsMinimaxStrategy (diagonal d) q ↔ q.weights 0 = 0) := by
  intro d
  obtain ⟨hv, hr, hc⟩ := zero_value_and_supports d ⟨0, by norm_num [d]⟩ ⟨1, by norm_num [d]⟩
  refine ⟨hv, (hr p).trans ⟨fun h => h 1 (by norm_num [d]), ?_⟩,
    (hc q).trans ⟨fun h => h 0 (by norm_num [d]), ?_⟩⟩ <;>
    intro h i <;> fin_cases i <;> norm_num [d, h]

-- One zero entry already suffices for the zero-value case, without a negative entry.
example : let d : Fin 2 → ℝ := ![3, 0]
    (∀ p, IsMaximinStrategy (diagonal d) p) ∧
      ∀ q, IsMinimaxStrategy (diagonal d) q ↔ q.weights 0 = 0 := by
  intro d
  obtain ⟨_, hr, hc⟩ := zero_value_and_supports d ⟨1, by norm_num [d]⟩ ⟨1, by norm_num [d]⟩
  constructor
  · intro p
    apply (hr p).2
    intro i; fin_cases i <;> norm_num [d]
  · intro q
    apply (hc q).trans
    refine ⟨fun h => h 0 (by norm_num [d]), ?_⟩
    intro h i; fin_cases i <;> norm_num [d, h]

-- Every distribution is optimal on both sides of a nonempty all-zero diagonal.
example {n : ℕ} (hn : 0 < n) (p q : StdSimplex ℝ (Fin n)) :
    IsMaximinStrategy (diagonal (fun _ : Fin n => (0 : ℝ))) p ∧
      IsMinimaxStrategy (diagonal (fun _ : Fin n => (0 : ℝ))) q := by
  obtain ⟨_, hr, hc⟩ := zero_value_and_supports (fun _ : Fin n => (0 : ℝ))
    ⟨⟨0, hn⟩, le_rfl⟩ ⟨⟨0, hn⟩, le_rfl⟩
  exact ⟨(hr p).2 (by simp), (hc q).2 (by simp)⟩

-- Negative value, positive probabilities: the unique mixture is (4/7, 2/7, 1/7).
example : let d : Fin 3 → ℝ := ![-1, -2, -4]
    matrixGameValue (diagonal d) = -(4 / 7) ∧ ∃ s : StdSimplex ℝ (Fin 3),
      s.weights 0 = 4 / 7 ∧ s.weights 1 = 2 / 7 ∧ s.weights 2 = 1 / 7 ∧
      (∀ p, IsMaximinStrategy (diagonal d) p ↔ p = s) ∧
      ∀ q, IsMinimaxStrategy (diagonal d) q ↔ q = s := by
  intro d
  obtain ⟨_, hv, s, hs, hr, hc⟩ := same_sign_value_and_strategies (by decide) d
    (Or.inr (by intro i; fin_cases i <;> norm_num [d]))
  have v : (∑ i, (d i)⁻¹)⁻¹ = -(4 / 7) := by norm_num [Fin.sum_univ_three, d]
  refine ⟨hv.trans v, s, ?_, ?_, ?_, hr, hc⟩
  all_goals rw [(hs _).1, v]; norm_num [d]

-- A two-action positive game with unequal entries has value 6/5.
example : matrixGameValue (diagonal (![2, 3] : Fin 2 → ℝ)) = 6 / 5 := by
  rw [value_eq (by decide), ite_eq_left (Or.inl (by intro i; fin_cases i <;> norm_num))]
  norm_num [Fin.sum_univ_two]

end MathlibExtTest.DiagonalGame

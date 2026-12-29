/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PolicyGuidedSearch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for best-first search by the ratio of prefix count to positive prefix probability

* Steps `true` and `false` with probabilities `3/4` and `1/4` after every prefix, and the answer
  `y = [false]`, of probability `1/4` and key `8`. The run `∅, [true], [true, true], [false]`, with
  keys `1`, `8/3`, `16/3` and `8`, is checked step by step: it visits `y` at the fourth visit, the
  bound after three visits without `y` is `4 ≤ 8`, and the run can make a fourth visit.
* A step of probability `0`: steps `true` and `false` with probabilities `1` and `0`. The two
  prefixes `∅` and `[true]` have keys `1` and `2`, so the count with `C = 2` is attained.
-/

open Finset

namespace Cslib.MachineLearning.PolicyGuidedSearch

/-! ### Probabilities `3/4` and `1/4` -/

-- The policy.
private noncomputable def π₁ : List Bool → Bool → ℝ := fun _ a ↦ if a then 3 / 4 else 1 / 4

private theorem hπ₁0 : ∀ p a, 0 ≤ π₁ p a := fun p a ↦ by cases a <;> norm_num [π₁]

private theorem hπ₁1 : ∀ p, ∑ a, π₁ p a ≤ 1 := fun p ↦ by norm_num [π₁]

-- The run `∅, [true], [true, true], [false]`.
private def v₁ : ℕ → List Bool := fun i ↦
  if i = 0 then [] else if i = 1 then [true] else if i = 2 then [true, true] else [false]

private theorem run₁ : IsBestFirstRun π₁ v₁ 4 := by
  intro i hi
  interval_cases i
  · refine ⟨⟨fun j hj ↦ absurd hj (by omega), Or.inl rfl⟩, by norm_num [v₁, seqProb], ?_⟩
    rintro q ⟨-, rfl | ⟨j, hj, -⟩⟩ -
    · exact le_rfl
    · omega
  · refine ⟨⟨fun j hj ↦ by interval_cases j; simp [v₁],
      Or.inr ⟨0, by omega, true, by simp [v₁]⟩⟩, by norm_num [v₁, seqProb, π₁], ?_⟩
    rintro q ⟨hnv, rfl | ⟨j, hj, a, rfl⟩⟩ -
    · exact absurd rfl (hnv 0 (by omega))
    · interval_cases j; cases a <;> norm_num [key, v₁, seqProb, π₁]
  · refine ⟨⟨fun j hj ↦ by interval_cases j <;> simp [v₁],
      Or.inr ⟨1, by omega, true, by simp [v₁]⟩⟩, by norm_num [v₁, seqProb, π₁], ?_⟩
    rintro q ⟨hnv, rfl | ⟨j, hj, a, rfl⟩⟩ -
    · exact absurd rfl (hnv 0 (by omega))
    · interval_cases j <;> cases a <;>
        first
        | (exfalso; apply hnv 1 (by omega); simp [v₁]; done)
        | norm_num [key, v₁, seqProb, π₁]
  · refine ⟨⟨fun j hj ↦ by interval_cases j <;> simp [v₁],
      Or.inr ⟨0, by omega, false, by simp [v₁]⟩⟩, by norm_num [v₁, seqProb, π₁], ?_⟩
    rintro q ⟨hnv, rfl | ⟨j, hj, a, rfl⟩⟩ -
    · exact absurd rfl (hnv 0 (by omega))
    · interval_cases j <;> cases a <;>
        first
        | (exfalso; apply hnv 1 (by omega); simp [v₁]; done)
        | (exfalso; apply hnv 2 (by omega); simp [v₁]; done)
        | norm_num [key, v₁, seqProb, π₁]

-- The answer `[false]` has probability `1/4` and is visited at the fourth visit.
example : seqProb π₁ [false] = 1 / 4 ∧ v₁ 3 = [false] := by
  norm_num [seqProb, π₁, v₁]

-- After three visits without `[false]`, the bound is `4 ≤ 8`, and a fourth visit exists.
example : ((3 : ℕ) + 1 : ℝ) ≤ ((([false] : List Bool).length : ℝ) + 1) / seqProb π₁ [false] ∧
    ∃ w : ℕ → List Bool, IsBestFirstRun π₁ w (3 + 1) ∧ ∀ i < 3, w i = v₁ i := by
  have hy : 0 < seqProb π₁ [false] := by norm_num [seqProb, π₁]
  have h3 : IsBestFirstRun π₁ v₁ 3 := fun i hi ↦ run₁ i (by omega)
  have hne : ∀ i < 3, v₁ i ≠ [false] := fun i hi ↦ by interval_cases i <;> simp [v₁]
  exact ⟨(visits_le hπ₁0 hπ₁1 hy).1 v₁ 3 h3 hne, (visits_le hπ₁0 hπ₁1 hy).2.1 v₁ 3 h3 hne⟩

-- The prefixes of key at most `8` form a finite set.
example : {p : List Bool | (p.length + 1 : ℝ) ≤ 8 * seqProb π₁ p}.Finite :=
  (card_le_of_key_le hπ₁0 hπ₁1 8).2.1

/-! ### A step of probability `0` -/

-- The policy.
private noncomputable def π₀ : List Bool → Bool → ℝ := fun _ a ↦ if a then 1 else 0

-- The prefixes `∅` and `[true]` have positive probability and keys at most `2`, attaining the bound
-- for positive-probability prefixes.
example : (({[], [true]} : Finset (List Bool)).card : ℝ) ≤ 2 ∧
    ({[], [true]} : Finset (List Bool)).card = 2 := by
  refine ⟨(card_le_of_key_le (π := π₀) (fun p a ↦ by cases a <;> norm_num [π₀])
    (fun p ↦ by norm_num [π₀]) 2).1 (by norm_num) _ fun p hp ↦ ?_, by decide⟩
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num [seqProb, π₀]

end Cslib.MachineLearning.PolicyGuidedSearch

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SharedSpacerGaps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for shared-spacer gaps in two CRISPR arrays -/

open MeasureTheory WantedExt.Biology.SharedSpacerGapsWanted

-- An array shares each of its spacers with itself: the `i`-th shared position is `i`.
example (s : ℕ → unitInterval) (i : ℕ) : sharedPosition s s i = i := by
  cases i <;> simp [sharedPosition]

-- With unit waiting times, two insertions happen by time `5 / 2`.
example (u : Fin 3 × ℕ → unitInterval) (L : Fin 2 × Fin 2 × ℕ → ℝ) (ℓ : Fin 2) :
    birthCount (u, fun _ => 1, L) ℓ (5 / 2) = 2 := by
  have h : ∃ n, (5 / 2 : ℝ) < insertionTime (u, fun _ => 1, L) ℓ n :=
    ⟨2, by norm_num [insertionTime]⟩
  rw [birthCount, dite_eq_left h, Nat.find_eq_iff]
  refine ⟨by norm_num [insertionTime], fun n hn => ?_⟩
  interval_cases n <;> norm_num [insertionTime]

-- For `T = 0` no spacer is lost, so consecutive shared spacers are adjacent in both arrays.
example : (noiseLaw 1 1).real {ω | sharedPosition (array ω 0 0) (array ω 1 0) 2 -
    sharedPosition (array ω 0 0) (array ω 1 0) 1 = 1} = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    shared_spacer_gap_laws 1 1 0 one_pos one_pos le_rfl 1 (by simp)
  simpa using ((h 2 le_rfl).2.2 0).1

-- The gaps after the first shared spacer have the same joint law for every insertion rate.
example {θ θ' ρ T : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (hρ : 0 < ρ) (hT : 0 ≤ T) :
    let gaps := fun ω (i : ℕ) =>
      (sharedPosition (array ω 0 T) (array ω 1 T) (i + 2) -
          sharedPosition (array ω 0 T) (array ω 1 T) (i + 1),
        sharedPosition (array ω 1 T) (array ω 0 T) (i + 2) -
          sharedPosition (array ω 1 T) (array ω 0 T) (i + 1))
    (noiseLaw θ ρ).map gaps = (noiseLaw θ' ρ).map gaps := by
  let p : unitInterval := ⟨Real.exp (-ρ * T), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (by nlinarith)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    shared_spacer_gap_laws θ ρ T hθ hρ hT p rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h'⟩ :=
    shared_spacer_gap_laws θ' ρ T hθ' hρ hT p rfl
  exact h.map_eq.trans h'.map_eq.symm

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeMajority
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open BooleanCube Real
open scoped BigOperators

-- At correlation 1/2 the limiting bound is 1/3, with one threshold for all dimensions.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (f : BoolCube n → ℝ), (∀ x, |f x| ≤ 1) →
      𝔼 x, f x = 0 → (∀ i, boolInfluence f i ≤ τ) → boolNoiseStab (1 / 2) f ≤ 1 / 3 + ε := by
  have h := majority_is_stablest (ρ := 1 / 2) (by norm_num) (by norm_num) hε
  have hs := arcsin_eq_of_sin_eq sin_pi_div_six (by constructor <;> linarith [pi_pos])
  rwa [hs, show 2 / π * (π / 6) = 1 / 3 by field_simp; norm_num] at h

-- The dimension-zero cube needs no lower bound on the number of coordinates.
example {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 < ε) :
    boolNoiseStab ρ (fun _ : BoolCube 0 => 0) ≤ 2 / π * arcsin ρ + ε := by
  obtain ⟨_, _, h⟩ := majority_is_stablest hρ hρ' hε
  exact h 0 _ (by simp) (by simp) (fun i => Fin.elim0 i)

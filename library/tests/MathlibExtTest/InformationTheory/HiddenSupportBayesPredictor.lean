/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenSupportBayesPredictor
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

example {n : ℕ} (x : Fin n → Fin 5) (hx : univ.image x = {0}) :
    let F := (univ : Finset (Fin 5)).powersetCard 2
    let p := fun (A : Finset (Fin 5)) (j : Fin 5) =>
      if j ∈ A then (1 : ℝ) / 2 else 0
    let w := fun A : Finset (Fin 5) => (F.card : ℝ)⁻¹ * ∏ t, p A (x t)
    let Z := ∑ A ∈ F, w A
    let q := fun j : Fin 5 => (∑ A ∈ F, w A * p A j) / Z
    0 < Z ∧ q 0 = 1 / 2 ∧ q 1 = 1 / 8 := by
  intro F p w Z q
  have hobs : (univ.image x).card ≤ 2 := by simp [hx]
  have h := InformationTheory.hidden_support_bayes_predictor
    (s := 2) x (by decide) (by decide) hobs
  have hf (j : Fin 5) :
      q j = if j ∈ univ.image x then (1 : ℝ) / 2
        else (2 - ((univ.image x).card : ℝ)) /
          (2 * (5 - ((univ.image x).card : ℝ))) := h.2.1 j
  refine ⟨h.1, ?_, ?_⟩
  · simpa [hx] using hf 0
  · have h1 := hf 1
    norm_num [hx] at h1
    exact h1

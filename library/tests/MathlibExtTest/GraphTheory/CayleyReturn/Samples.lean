/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Samples
import Mathlib.Tactic.NormNum

open MathlibExt.GraphTheory.CayleyReturn

-- Two identical columns have zero determinant even on an infinite set of rows.
example (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Fin 2 → ℕ, (∀ i, |f (s i)| ≤ δ) → ∀ i, |f i| ≤ 5 ^ 2 * δ := by
  obtain ⟨s, hs⟩ := exists_samples (d := 2) (fun i (_ : Unit) ↦ f i) hδ
    ⟨2, fun i _ ↦ hf i⟩ (by intro u v; simp [Matrix.det_fin_two]; positivity)
  exact ⟨s, hs () δ le_rfl⟩

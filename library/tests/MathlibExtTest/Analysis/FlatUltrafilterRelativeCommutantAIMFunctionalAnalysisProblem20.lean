/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FlatUltrafilterRelativeCommutantAIMFunctionalAnalysisProblem20

/-! # Consequences of flatness for central operator sequences -/

open Filter Topology
open MathlibExt.Analysis.FlatUltrafilterRelativeCommutantAIMFunctionalAnalysisProblem20Wanted

private noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

example (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (x : ℕ → (H →L[ℂ] H)) (hx : ∀ n, ‖x n‖ ≤ 1)
    (hc : ∀ a : H →L[ℂ] H, Tendsto (fun n => ‖x n * a - a * x n‖) (U : Filter ℕ) (𝓝 0))
    (hs : ∀ c : ℂ, ¬ Tendsto (fun n => ‖x n - c • (1 : H →L[ℂ] H)‖) (U : Filter ℕ) (𝓝 0)) :
    ∃ h : ℕ → ℕ → ℝ,
      (∀ n j, 0 ≤ h n j ∧ h n j ≤ 1) ∧
      (∀ n j, h n (j + 1) ≤ h n j) ∧
      (∀ n, h n 0 = 1) ∧
      (∀ n, Tendsto (h n) atTop (𝓝 0)) ∧
      Tendsto (fun n => ⨆ j, |h n j - h n (2 * j + 1)|) (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨h, hrange, hmono, hzero, hlim, hflat⟩ :=
    nontrivialRelativeCommutantFlat_holds U hU ⟨x, ⟨1, hx⟩, hc, hs⟩
  exact ⟨h, hrange, fun n j => hmono n (Nat.le_succ j), hzero, hlim,
    hflat _ (by
      intro i j hij
      change 2 * i + 1 < 2 * j + 1
      omega)⟩

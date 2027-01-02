/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.MinimizerContinuation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-! # Tests for the implicit-function continuation of a minimiser -/

open MathlibExt.MinimizerContinuation

-- The least-squares objective of the identity observables on pairs of points of the plane.
private lemma contDiffOn_sumSq :
    ContDiffOn ℝ 2 (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ ∑ i, (x.1 i - x.2 i) ^ 2)
      (interior Set.univ ×ˢ Set.univ) := by
  apply ContDiff.contDiffOn
  fun_prop

private lemma isMinOn_sumSq (φ₀ : Fin 2 → ℝ) :
    IsMinOn (fun θ : Fin 2 → ℝ ↦ ∑ i, (θ i - φ₀ i) ^ 2) Set.univ φ₀ :=
  isMinOn_iff.2 fun θ _ ↦ by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity

-- The data point itself minimises the objective, so the gradient vanishes there.
example (φ₀ : Fin 2 → ℝ) :
    fderiv ℝ (fun θ : Fin 2 → ℝ ↦ ∑ i, (θ i - φ₀ i) ^ 2) φ₀ (Pi.single 0 1) = 0 :=
  congrFun (exists_continuation _ Set.univ contDiffOn_sumSq φ₀ φ₀ (by simp)
    (isMinOn_sumSq φ₀)).1 0

-- The mixed second derivative is `-2` times the sensitivity of the observable.
example (θ φ : Fin 2 → ℝ) (n i : Fin 2) :
    fderiv ℝ (fun φ' : Fin 2 → ℝ ↦
        fderiv ℝ (fun θ' : Fin 2 → ℝ ↦ ∑ k, (θ' k - φ' k) ^ 2) θ (Pi.single n 1))
      φ (Pi.single i 1) = -2 * fderiv ℝ (fun θ' : Fin 2 → ℝ ↦ θ' i) θ (Pi.single n 1) :=
  (exists_continuation _ Set.univ contDiffOn_sumSq 0 0 (by simp) (isMinOn_sumSq 0)).2.2
    (fun θ ↦ θ) (fun _ _ ↦ rfl) θ (by simp) φ n i

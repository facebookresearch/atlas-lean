/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Optimization.ThresholdRidge

/-! # Tests for positive-weight refits and iterative support selection -/

open Matrix

-- Empty supports introduce no coefficients, even with a nonzero response.
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    X.thresholdRidgeStep y (show (0 : ℝ) < 1 from zero_lt_one) 1 ∅ = ∅ := by
  classical
  simp [thresholdRidgeStep]

-- At tolerance zero, even a zero coefficient is retained; deleted columns do not reappear.
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (s : Finset (Fin 3)) {lam : ℝ} (hlam : 0 < lam) : X.thresholdRidgeStep y hlam 0 s = s := by
  classical
  ext j
  simp only [thresholdRidgeStep, Finset.mem_filter]
  exact ⟨And.left, fun hj => ⟨hj, hj, abs_nonneg _⟩⟩

-- Positive regularization identifies a unique refit even if every column vanishes.
example (y : EuclideanSpace ℝ (Fin 2)) (s : Finset (Fin 3)) {lam : ℝ} (hlam : 0 < lam)
    (v w : EuclideanSpace ℝ s)
    (hv : IsMinOn ((0 : Matrix (Fin 2) (Fin 3) ℝ).restrictedRidgeLoss y lam s) Set.univ v)
    (hw : IsMinOn ((0 : Matrix (Fin 2) (Fin 3) ℝ).restrictedRidgeLoss y lam s) Set.univ w) :
    v = w := ((isMinOn_restrictedRidgeLoss_iff _ _ hlam _ _).mp hv).trans
      ((isMinOn_restrictedRidgeLoss_iff _ _ hlam _ _).mp hw).symm

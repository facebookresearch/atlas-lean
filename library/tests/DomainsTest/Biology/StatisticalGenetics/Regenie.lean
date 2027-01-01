/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.Regenie

/-! # Fold exclusion, penalty selection, and chromosome masking in REGENIE -/

open Domains.Biology.StatisticalGenetics.Regenie
open Cslib.MachineLearning.LeastSquares
open scoped Matrix

namespace DomainsTest.Biology.StatisticalGenetics.Regenie

variable {n c m b r f : ℕ} (D : Study n c m b r f)

-- The first level uses the total marker count, not the number of markers in the block.
example (a : Fin b) (j : Fin r) (k : Fin f) :
    let s := D.training k
    let lam := penalty m (D.grid j)
    IsMaxOn (ridgePosterior (rows (D.design a) s) (D.response ∘ s.orderEmbOfFin rfl)
      1 (Real.toNNReal lam)⁻¹) Set.univ (fit (D.design a) D.response s lam) :=
  (fit_spec (D.design a) D.response (D.training k) D.markers (D.grid j)).2.1

-- Individuals in the same fold are excluded from its regressions.
example (i j : Fin n) (h : D.fold j = D.fold i) :
    j ∉ Set.range ((D.training (D.fold i)).orderEmbOfFin rfl) := by
  rw [D.training_indices]
  exact fun hj => hj h

-- Selecting over two penalties does no worse than either single choice.
example (grid : Fin 2 → Set.Ioo (0 : ℝ) 1) :
    ∃ j, D.loss (grid j) ≤ D.loss (grid 0) ∧ D.loss (grid j) ≤ D.loss (grid 1) := by
  obtain ⟨j, hj, _⟩ := D.select grid
  exact ⟨j, hj 0, hj 1⟩

-- When all blocks are on the tested chromosome, no predictor remains.
example (chr : ℕ) (h : ∀ j, D.chromosome j = chr) (η : Fin f → Fin b × Fin r → ℝ) :
    D.loco η chr = 0 := by
  funext i
  simp [D.loco_eq, h]

-- A variant in the covariate span has zero projected norm and the totalized score is zero.
example (h2 : Set.Ioo (0 : ℝ) 1) (chr : ℕ) (α : Fin c → ℝ) :
    D.linearScore h2 chr (D.X *ᵥ α) = 0 := by
  simp [Study.linearScore, Matrix.mulVec_mulVec, (D.project α).1]

end DomainsTest.Biology.StatisticalGenetics.Regenie

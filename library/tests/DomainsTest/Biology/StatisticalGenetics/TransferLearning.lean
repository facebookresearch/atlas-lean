/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.TransferLearning
import Mathlib.Tactic.NormNum

/-! # Tests for the transfer-learning iterations of polygenic scores -/

namespace DomainsTest.Biology.StatisticalGenetics.TransferLearning

open Matrix WantedExt.Biology.TransferLearningWanted

/-- With a single LD block the LD-block iteration is the full iteration, here for an empty
sample (`N = 0`), which the hypotheses of `transferLearningUpdate` exclude. -/
example {M P : ℕ} (G : Matrix (Fin 0) (Fin M) ℝ) (C : Matrix (Fin 0) (Fin P) ℝ)
    (Y : Fin 0 → ℝ) (γ : Fin P → ℝ) (βpre : Fin M → ℝ) (α : ℝ) (r : ℕ) :
    iterate α (Gᵀ *ᵥ Y) (blockGram (fun _ => (0 : Fin 1)) (Gᵀ * G)) (Gᵀ *ᵥ (C *ᵥ γ)) βpre r =
      iterate α (Gᵀ *ᵥ Y) (Gᵀ * G) (Gᵀ *ᵥ (C *ᵥ γ)) βpre r := by
  have h : blockGram (fun _ => (0 : Fin 1)) (Gᵀ * G) = Gᵀ * G := by
    funext j k
    simp [blockGram]
  rw [h]

/-- With two LD blocks and Gram entries across them, the LD-block step differs from the full
step: for the all-ones `2 × 2` Gram matrix, start `(1, 1)`, rate `1` and zero cross products,
the full step gives `-1` at the first marker and the LD-block step gives `0`. -/
example : iterate 1 0 (blockGram (fun j : Fin 2 => j) (fun _ _ => (1 : ℝ))) 0 (fun _ => 1) 1 ≠
    iterate 1 0 (fun _ _ => (1 : ℝ)) 0 (fun _ => 1) 1 := by
  intro h
  have h0 := congrFun h 0
  simp [iterate, update, blockGram, Matrix.mulVec, dotProduct] at h0
  norm_num at h0

/-- From a single candidate, the validation-selected pair is that candidate. -/
example {M : ℕ} (s H : Fin M → ℝ) (A : Matrix (Fin M) (Fin M) ℝ) (start : Fin M → ℝ)
    (acc : (Fin M → ℝ) → ℝ) :
    selectParameters acc (fun p : ℝ × ℕ => iterate p.1 s A H start p.2) {((1 : ℝ) / 2, 3)}
      (Finset.singleton_nonempty _) = (1 / 2, 3) :=
  Finset.mem_singleton.mp
    (Classical.choose_spec (Finset.exists_max_image _ _ (Finset.singleton_nonempty _))).1

/-- One full step from zero effects moves along the cross product `GᵀY` (no covariates):
`β₁ = α GᵀY`. -/
example {N M : ℕ} (G : Matrix (Fin N) (Fin M) ℝ) (Y : Fin N → ℝ) (α : ℝ) :
    iterate α (Gᵀ *ᵥ Y) (Gᵀ * G) 0 0 1 = α • (Gᵀ *ᵥ Y) := by
  simp [iterate, update]

end DomainsTest.Biology.StatisticalGenetics.TransferLearning

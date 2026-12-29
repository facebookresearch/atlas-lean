/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SpatialMultimodalPCAPosterior
import Mathlib.Tactic.FinCases

/-! Tests for posterior latent factors in spatial multimodal probabilistic PCA.

* With one modality of unit weight, the posterior precision is `Σ⁻¹ + v⁻¹ I` and the projected
  score of a factor is `v⁻¹ Yᵀ w_l`, the untempered single-modality quantities.
* One site, one factor and one modality, with unit spatial variance, unit loading, unit noise
  variance and unit weight: the posterior precision is `1 + 1`, the evidence is positive and
  finite, the posterior is a probability measure, and the factor's posterior mean is
  `(1 + 1)⁻¹ y`, half the observation.
-/

namespace DomainsTest.Biology.Omics.SpatialMultimodalPCAPosterior

open ProbabilityTheory.SpatialMultimodalPCA Matrix MeasureTheory
open scoped NNReal

example {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ) (v : Fin 1 → ℝ≥0) :
    posteriorPrecision cov v (fun _ ↦ 1) = cov⁻¹ + ((v 0 : ℝ)⁻¹) • 1 := by
  simp [posteriorPrecision]

example {d n : ℕ} {m : Fin 1 → ℕ} (W : ∀ k, Matrix (Fin (m k)) (Fin d) ℝ) (v : Fin 1 → ℝ≥0)
    (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) (l : Fin d) :
    projectedScore W v (fun _ ↦ 1) Y l = ((v 0 : ℝ)⁻¹) • ((Y 0)ᵀ *ᵥ fun j ↦ W 0 j l) := by
  simp [projectedScore]

/-- The spatial covariance of one site under a constant unit kernel is the identity. -/
theorem oneSite_cov : (Matrix.of fun _ _ : Fin (1 : ℕ+) ↦ (1 : ℝ)) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rfl

/-- With one site of unit spatial variance, unit noise variance and unit weight, the posterior
precision is `1 + 1`. -/
theorem oneSite_precision :
    posteriorPrecision (Matrix.of fun _ _ : Fin (1 : ℕ+) ↦ (1 : ℝ)) (fun _ : Fin (1 : ℕ+) ↦ 1)
      (fun _ ↦ 1) = 1 + 1 := by
  rw [posteriorPrecision, oneSite_cov, inv_one]
  change (1 : Matrix (Fin 1) (Fin 1) ℝ) + (∑ _k : Fin 1, (1 : ℝ) / ((1 : ℝ≥0) : ℝ)) • 1 = 1 + 1
  simp

example (Y : ∀ _ : Fin (1 : ℕ+), Matrix (Fin (1 : ℕ+)) (Fin (1 : ℕ+)) ℝ) :
    let cov := Matrix.of fun _ _ : Fin (1 : ℕ+) ↦ (1 : ℝ)
    let W : ∀ _ : Fin (1 : ℕ+), Matrix (Fin (1 : ℕ+)) (Fin (1 : ℕ+)) ℝ := fun _ ↦ 1
    let joint := weightedLatentJoint cov W (fun _ ↦ 1) (fun _ ↦ 1) Y
    let posterior := (joint Set.univ)⁻¹ • joint
    0 < joint Set.univ ∧ joint Set.univ < ⊤ ∧ posterior Set.univ = 1 ∧
      ∫ z, z 0 ∂posterior =
        WithLp.toLp 2 ((1 + 1 : Matrix (Fin (1 : ℕ+)) (Fin (1 : ℕ+)) ℝ)⁻¹ *ᵥ
          projectedScore W (fun _ ↦ 1) (fun _ ↦ 1) Y 0) := by
  have hcov : (Matrix.of fun i j : Fin (1 : ℕ+) ↦
      (fun _ _ : Unit ↦ (1 : ℝ)) ((fun _ ↦ ()) i) ((fun _ ↦ ()) j)).PosDef := by
    change (Matrix.of fun _ _ : Fin (1 : ℕ+) ↦ (1 : ℝ)).PosDef
    rw [oneSite_cov]
    exact PosDef.one
  obtain ⟨hpos, htop, -, huniv, -, -, hmean⟩ := spatialMultimodalPCAPosterior
    (K := 1) (d := 1) (n := 1) (m := fun _ ↦ ((1 : ℕ+) : ℕ)) (fun _ ↦ ()) (fun _ _ ↦ (1 : ℝ))
    hcov (fun _ ↦ 1)
    (fun _ ↦ by
      change (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
      simp) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ 1)
    (fun _ ↦ one_pos) Y
  refine ⟨hpos, htop, huniv, ?_⟩
  rw [(hmean 0).2]
  change WithLp.toLp 2 ((posteriorPrecision (Matrix.of fun _ _ : Fin (1 : ℕ+) ↦ (1 : ℝ))
    (fun _ ↦ 1) (fun _ ↦ 1))⁻¹ *ᵥ _) = _
  rw [oneSite_precision]

end DomainsTest.Biology.Omics.SpatialMultimodalPCAPosterior

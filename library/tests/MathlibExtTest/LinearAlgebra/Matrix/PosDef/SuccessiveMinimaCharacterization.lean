/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.SuccessiveMinimaCharacterization

open Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- `λ_k` is attained by `k + 1` linearly independent integral vectors with `Q ≤ λ_k`.
example {v : Fin g → Fin g → ℤ} (hv : IsGreedyMinima Y v) (k : Fin g) :
    ∃ w : Fin (k.val + 1) → Fin g → ℤ,
      LinearIndependent ℝ (fun i ↦ (Int.cast ∘ w i : Fin g → ℝ)) ∧
      ∀ i, (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i) ≤
        (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k) :=
  (hv.isLeast_linearIndependent k).1

-- Any `k + 1` linearly independent integral vectors have one with `Q ≥ λ_k`.
example {v : Fin g → Fin g → ℤ} (hv : IsGreedyMinima Y v) (k : Fin g)
    (w : Fin (k.val + 1) → Fin g → ℤ)
    (hw : LinearIndependent ℝ (fun i ↦ (Int.cast ∘ w i : Fin g → ℝ))) :
    ∃ i, (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k) ≤
      (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i) := by
  by_contra! h
  obtain ⟨i, hi⟩ : ∃ i, (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i) =
      (Finset.univ.image fun i ↦ (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i)).max'
        (Finset.univ_nonempty.image _) := by
    simpa [eq_comm] using Finset.max'_mem _ (Finset.univ_nonempty.image _)
  have := (hv.isLeast_linearIndependent k).2 ⟨w, hw, fun j ↦ hi ▸
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  exact absurd (h i) (not_lt.mpr this)

-- Two greedy families have the same values, so the chosen minima `succMin` are those of any
-- greedy family.
example (hY : Y.PosDef) {v : Fin g → Fin g → ℤ} (hv : IsGreedyMinima Y v) (k : Fin g) :
    (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k) = hY.succMin k :=
  hY.isGreedyMinima_greedyMinVec.quadForm_eq hv k

-- For `k = 0`, one nonzero integral vector: `λ₁` again.
example {v : Fin g → Fin g → ℤ} (hv : IsGreedyMinima Y v) (hg : 0 < g) (y : Fin g → ℤ)
    (hy : (Int.cast ∘ y : Fin g → ℝ) ≠ 0) :
    (Int.cast ∘ v ⟨0, hg⟩ : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v ⟨0, hg⟩) ≤
      (Int.cast ∘ y : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ y) :=
  (hv.isLeast_linearIndependent ⟨0, hg⟩).2
    ⟨fun _ ↦ y, (linearIndependent_unique_iff (ι := Fin 1)).mpr hy, fun _ ↦ le_rfl⟩

-- The whole statement for a positive definite matrix.
example (hY : Y.PosDef) : ∃ v : Fin g → Fin g → ℤ, IsGreedyMinima Y v ∧
    ∀ k : Fin g, IsLeast {c : ℝ | ∃ w : Fin (k.val + 1) → Fin g → ℤ,
        LinearIndependent ℝ (fun i ↦ (Int.cast ∘ w i : Fin g → ℝ)) ∧
        ∀ i, (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i) ≤ c}
      ((Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k)) := by
  obtain ⟨v, hv, -, -, -, -, h, -⟩ := hY.successiveMinima_properties
  exact ⟨v, hv, h⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.ImplicitFunctionNeighborhoods

open Set ContinuousLinearMap

-- For subtraction, the example extracts the value at zero and the zero-set equivalence on A × B.
example : ∃ (A B : Set (Fin 1 → ℝ)) (g : (Fin 1 → ℝ) → (Fin 1 → ℝ)), (0 : Fin 1 → ℝ) ∈ A ∧
    g 0 = 0 ∧ ∀ x ∈ A, ∀ y ∈ B, (y - x = 0 ↔ y = g x) := by
  have hD : fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 - p.1) (0, 0) =
      snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ) - fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ) :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).fderiv
  have hi : (fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 - p.1) (0, 0) ∘L
      inr ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).IsInvertible := by
    have h : (snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ) - fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∘L
        inr ℝ (Fin 1 → ℝ) (Fin 1 → ℝ) = (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ) :
          (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) := by
      ext v i; simp
    rw [hD, h]; exact isInvertible_equiv
  obtain ⟨A, B, g, -, ha, -, -, -, -, hg, -, hiff, -⟩ :=
    EuclideanImplicitFunction.exists_unique_implicit_graph (k := 0) (U := univ)
      (F := fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 - p.1) (a := 0) (b := 0) isOpen_univ
      (contDiff_snd.sub contDiff_fst).contDiffOn (mem_univ _) (by simp) hi
  exact ⟨A, B, g, ha, hg, hiff⟩

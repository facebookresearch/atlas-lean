/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.Resultant.FixedSizeVanishing

/-! # Fixed sizes versus actual degrees in the resultant -/

open Polynomial FixedSizes

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Two nonzero constants have no roots, but both prescribed top coefficients vanish. -/
example : (1 : K[X]).resultant 1 1 2 = 0 ∧ (1 : K[X]).resultant 1 ≠ 0 := by
  constructor
  · apply (criterion _ _ 1 2 (by decide) (by decide) (by simp) (by simp)).mpr
    exact Or.inr (by simp [coeff_one])
  · simp

/-- The default determinant of two zero polynomials is empty, unlike the fixed-size one. -/
example : (0 : K[X]).resultant 0 1 1 = 0 ∧ (0 : K[X]).resultant 0 ≠ 0 := by
  constructor
  · apply (criterion _ _ 1 1 (by decide) (by decide) (by simp) (by simp)).mpr
    exact Or.inr (by simp)
  · simp

/-- Both orders of a zero polynomial and a full-degree linear polynomial have a common root. -/
example : (0 : K[X]).resultant X 2 1 = 0 ∧ (X : K[X]).resultant 0 1 2 = 0 := by
  constructor
  · exact (criterion _ _ 2 1 (by decide) (by decide) (by simp) (by simp)).mpr
      (Or.inl ⟨0, by simp⟩)
  · exact (criterion _ _ 1 2 (by decide) (by decide) (by simp) (by simp)).mpr
      (Or.inl ⟨0, by simp⟩)

/-- A single drop does not suffice when the other polynomial is `X`. -/
example (f : K[X]) (hf : f.natDegree ≤ 2) : f.resultant X 2 1 = 0 ↔ f.eval 0 = 0 := by
  simpa using criterion f X 2 1 (by decide) (by decide) hf (by simp)

/-- Two polynomials of full degree can share a root. -/
example : (X : K[X]).resultant (X ^ 2) 1 2 = 0 := by
  exact (criterion _ _ 1 2 (by decide) (by decide) (by simp) (by simp)).mpr
    (Or.inl ⟨0, by simp⟩)

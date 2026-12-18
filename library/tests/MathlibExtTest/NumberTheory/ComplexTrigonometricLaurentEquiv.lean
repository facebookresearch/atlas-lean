/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ComplexTrigonometricLaurentEquiv

open MetaMathlibExt LaurentPolynomial

example : ∃ e : LaurentPolynomial ℂ ≃ₐ[ℂ]
    (Algebra.adjoin ℂ
      ({fun t : ℝ ↦ (Real.cos t : ℂ), fun t : ℝ ↦ (Real.sin t : ℂ)} : Set (ℝ → ℂ))),
    ∀ t : ℝ, (e (T 1)).val t = Complex.exp (t*Complex.I) := by
  obtain ⟨e,h,_⟩ := complex_trigonometric_laurent_equiv
  exact ⟨e,fun t ↦ by simpa using h 1 t⟩

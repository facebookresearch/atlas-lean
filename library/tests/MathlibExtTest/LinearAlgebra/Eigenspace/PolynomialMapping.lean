/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.PolynomialMapping

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Eigenspace.PolynomialMapping

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (T : End ℂ V)

-- An empty point spectrum stays empty for every nonconstant polynomial, in any dimension.
example (h : ∀ r, ¬ T.HasEigenvalue r) (p : ℂ[X]) (hp : 0 < p.degree) (a : ℂ) :
    ¬ End.HasEigenvalue (aeval T p) a := by
  intro ha
  obtain ⟨r, hr, _⟩ := (T.hasEigenvalue_aeval_iff p hp a).mp ha
  exact h r hr

-- Squaring has two possible preimages of the eigenvalue one.
example : (T ^ 2).HasEigenvalue 1 ↔ T.HasEigenvalue 1 ∨ T.HasEigenvalue (-1) := by
  have h := T.hasEigenvalue_aeval_iff ((X : ℂ[X]) ^ 2) (by simp) 1
  rw [aeval_X_pow] at h
  simpa [and_or_left, exists_or] using h

end MathlibExtTest.LinearAlgebra.Eigenspace.PolynomialMapping

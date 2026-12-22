/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.BalancedTensorComplex

/-! # Tests for the balanced tensor complex -/

namespace BalancedTensorComplexTest

open WantedExt.CategoryTheory.BalancedTensorComplexWanted

variable (R : Type) [Ring R] (M : CochainComplex (ModuleCat.{0} Rᵐᵒᵖ) ℤ)
  (N : CochainComplex (ModuleCat.{0} R) ℤ)

/-- The degree objects of the complex are the direct sums of balanced components. -/
private theorem X_eq (n : ℤ) :
    ((balancedTensorComplex R M N).1.X n).carrier = degree R M N n :=
  rfl

/-- The differential on a pure tensor is `d_M m ⊗ x + (-1)^p m ⊗ d_N x`. -/
private theorem d_pure (p q n : ℤ) (h : p + q = n) (m : (M.X p).carrier)
    (x : (N.X q).carrier) :
    differential R M N n (pure R M N p q n h m x) =
      pure R M N (p + 1) q (n + 1) (by omega) ((M.d p (p + 1)).hom m) x +
        p.negOnePow • pure R M N p (q + 1) (n + 1) (by omega) m ((N.d q (q + 1)).hom x) :=
  differential_pure R M N p q n h m x

/-- The differential squares to zero. -/
private theorem d_comp_d (n : ℤ) :
    differential R M N (n + 1) ∘ₗ differential R M N n = 0 :=
  differential_comp_differential R M N n

end BalancedTensorComplexTest

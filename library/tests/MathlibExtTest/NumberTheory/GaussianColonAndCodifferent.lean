/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianColonAndCodifferent

open MetaMathlibExt

example : {x : QuadraticAlgebra ℚ (-1) 0 | ∀ y ∈ gaussianOrderLattice 1,
    x*(2*y) ∈ gaussianOrderLattice 2} = gaussianOrderLattice 1 :=
  gaussian_order_conductor_colon (f := 2) (by decide)

-- A half-integer pairs integrally with every Gaussian integer.
example : ∀ y ∈ gaussianOrderLattice 1, ∃ k : ℤ,
    Algebra.trace ℚ _ ((⟨1/2,0⟩ : QuadraticAlgebra ℚ (-1) 0)*y) = (k:ℚ) := by
  apply (gaussian_trace_dual_iff _).2
  exact ⟨1,0,by decide +kernel,by decide +kernel⟩

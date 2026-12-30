/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.DiscreteQuadraticCarlesonAIMAnalysisProblem67

/-!
# Tests for the discrete quadratic Carleson estimate
-/

namespace MathlibExtTest.Analysis.DiscreteQuadraticCarleson

open MathlibExt.Analysis.DiscreteQuadraticCarlesonAIMAnalysisProblem67Wanted

example (n : ℤ) (z : ℂ) (t : ℝ) :
    quadraticModulatedHilbert (Finsupp.single n z) n t = 0 := by
  unfold quadraticModulatedHilbert
  apply Finset.sum_eq_zero
  intro x hx
  simp [Finsupp.single_eq_of_ne (Finset.mem_filter.mp hx).2]

example (t : ℝ) : quadraticModulatedHilbert (Finsupp.single 1 1) 0 t =
    -Complex.exp (Complex.I * t) := by
  simp [quadraticModulatedHilbert, Finset.filter_singleton, div_neg]

example : ∃ C : ℝ, ∀ (f : ℤ →₀ ℂ) (t : ℤ → ℝ) (N : ℕ),
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      ‖∑ k ∈ f.support.filter (· ≠ n),
        f k * Complex.exp (Complex.I * t n * ((n - k : ℤ) : ℂ) ^ 2) / ((n - k : ℤ) : ℂ)‖ ^ 2 ≤
      C * ∑ k ∈ f.support, ‖f k‖ ^ 2 :=
  discreteQuadraticCarleson_holds

end MathlibExtTest.Analysis.DiscreteQuadraticCarleson

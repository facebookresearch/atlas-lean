/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.LaguerrePolarDerivative
import Mathlib.Tactic.Ring

namespace LaguerrePolarDerivativeTest
open Polynomial

-- A triple root in a zero-radius disk: the polar derivative is a genuine quadratic
-- and still has no other root.
example : let p : ℂ[X] := X ^ 3
    (p.polarDerivative 1).degree = 2 ∧ ∀ z ∈ (p.polarDerivative 1).roots, z = 0 := by
  let p : ℂ[X] := X ^ 3
  have roots (z : ℂ) (hz : z ∈ p.roots) : ‖z - 0‖ ≤ 0 := by
    simpa [p, roots_X_pow] using hz
  have h := polarDerivative_degree_and_roots_in_disk p 0 1 0 (by simp [p]) (by norm_num)
    roots (by norm_num)
  exact ⟨by simpa [p] using h.1, fun z hz ↦ by simpa using h.2 z hz⟩

-- For p=X²-1, a nonreal exterior pole 2i produces the root -i/2.
example : (((X ^ 2 - 1 : ℂ[X]).polarDerivative (2 * Complex.I)).eval (-Complex.I / 2)) = 0 := by
  have deg : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (n := 2) (1 : ℂ)
  simp [polarDerivative, deg, derivative_pow]; ring_nf; simp [Complex.I_sq]

-- With the pole on the boundary, exactness of the degree can fail completely.
example : ((X - C 1 : ℂ[X]) ^ 3).polarDerivative 1 = 0 := by
  rw [polarDerivative, natDegree_pow, natDegree_X_sub_C, derivative_pow, derivative_sub,
    derivative_X, derivative_C]; norm_num; rw [show (C (3 : ℂ) : ℂ[X]) = 3 from map_ofNat C 3]; ring

end LaguerrePolarDerivativeTest

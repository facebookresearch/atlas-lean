/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineEhrhartRootSetConnected
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the connectedness of the set of attainable canonical-line roots

The point $-1/2$ is a root of the degree-one CL-polynomial $2X + 1$, whose $h^*$-coefficients
are $1, 1$; the sets $\Omega_d$ are connected and nonempty.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 6.
-/

namespace MathlibExtTest.Combinatorics.CanonicalLineEhrhartRootSetConnected

open Polynomial MetaMathlibExt

noncomputable section

example : (-(1 / 2) : ℂ) ∈ canonicalLineRootSet 1 := by
  have hd : (2 * X + 1 : ℂ[X]).natDegree = 1 := by compute_degree!
  refine ⟨by norm_num [canonicalLine], 2 * X + 1, hd, ⟨1, [], one_ne_zero, by simp, ?_⟩, ?_, ?_⟩
  · simp only [hd, show ¬ Even 1 by decide, ↓reduceIte]
    exact ⟨by simp [clQuadraticProduct], by simp⟩
  · have h0 : hStarCoeff (2 * X + 1 : ℂ[X]) 0 = 1 := by
      simp [hStarCoeff, hd]
    have h1 : hStarCoeff (2 * X + 1 : ℂ[X]) 1 = 1 := by
      simp [hStarCoeff, hd, Finset.sum_range_succ]
    refine ⟨fun h => by simp [h] at hd, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hd] at hi ⊢
      interval_cases i <;> simp [h0, h1]
    · rw [hd] at hi
      interval_cases i <;> simp [h0, h1]
  · simp [IsRoot]

example : IsConnected (canonicalLineRootSet 4) :=
  canonicalLineRootSet_isConnected 4 (by norm_num)

example : (canonicalLineRootSet 2).Nonempty :=
  (canonicalLineRootSet_isConnected 2 (by norm_num)).nonempty

end

end MathlibExtTest.Combinatorics.CanonicalLineEhrhartRootSetConnected

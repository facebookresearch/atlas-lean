/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GaussianNewtonTransition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

namespace Matrix.GaussianNewtonTests

open Polynomial MathlibExt

-- All three rows, with symbolic parameters and the row-source convention.
example {R : Type*} [CommRing R] (q a b : R) : gaussianNewtonTransition q a b 3 =
    !![1, 0, 0; b - a, 1, 0; (b - a) * (b - a * q), (1 + q) * (b - a), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gaussianNewtonTransition, gaussBinom, Finset.prod_range_succ]

-- The quadratic polynomial itself has the advertised coordinates.
example {R : Type*} [CommRing R] (q a b : R) :
    geometricNewton q a 2 = geometricNewton q b 2 +
      C ((1 + q) * (b - a)) * geometricNewton q b 1 + C ((b - a) * (b - a * q)) := by
  have h := geometricNewton_eq_sum_transition q a b (2 : Fin 3)
  simp [Fin.sum_univ_three, gaussianNewtonTransition, gaussBinom, geometricNewton,
    Finset.prod_range_succ] at h ⊢
  exact h.trans (by ring)

-- At q=1 the last row of the ordinary binomial shift from −2 to 3 is (125,75,15,1).
example : gaussianNewtonTransition (1 : ℤ) (-2) 3 4 3 0 = 125 ∧
    gaussianNewtonTransition (1 : ℤ) (-2) 3 4 3 1 = 75 ∧
    gaussianNewtonTransition (1 : ℤ) (-2) 3 4 3 2 = 15 ∧
    gaussianNewtonTransition (1 : ℤ) (-2) 3 4 3 3 = 1 := by decide

-- Even q=2 in ℤ/4ℤ, a zero divisor, needs no division by a q-integer.
example : (gaussianNewtonTransition (2 : ZMod 4) 0 1 4)⁻¹ 3 1 = 2 := by
  rw [(gaussianNewtonTransition_pascal (2 : ZMod 4) 0 1 (3 : Fin 4) 1).2.1]; decide

end Matrix.GaussianNewtonTests

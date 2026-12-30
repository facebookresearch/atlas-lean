/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.Fin.VecNotation
import MathlibExt.RingTheory.ClusterAlgebra.TropicalCoefficients

open TropicalCoefficients Multiplicative

-- The empty family gives the trivial coefficient group.
example : geometric (tropical 0) := (rules 0 (Multiplicative ℤ)).1

-- The two minima can come from different vectors, including negative entries.
example : (tropical 2).plus (ofAdd ![-2, 4]) (ofAdd ![1, -3]) = ofAdd ![-2, -3] := by
  apply toAdd.injective
  exact funext (by decide)

-- Each coordinate agrees with Mathlib's min-tropical addition on the integers.
example {m : ℕ} (a b : Fin m → ℤ) (j : Fin m) :
    MinTropical.trop (((tropical m).plus (ofAdd a) (ofAdd b)).toAdd j) =
      MinTropical.trop (a j) + MinTropical.trop (b j) :=
  MinTropical.trop_min _ _

-- Auxiliary addition is idempotent here, whereas formal addition counts both copies.
example {m : ℕ} (p : Multiplicative (Fin m → ℤ)) :
    (tropical m).plus p p = p ∧
      (MonoidAlgebra.of ℕ _ p + MonoidAlgebra.of ℕ _ p).coeff p = 2 := by
  simp [tropical]

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.SplitQuadraticFibers

import Mathlib.Algebra.Field.ZMod

example :
    (Nat.card {v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) // ∑ i, v.1 i * v.2 i = 0} : ℤ) = 10 := by
  simpa using FiniteField.split_quadratic_counts (F := ZMod 2) 1 0

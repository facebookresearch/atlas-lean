/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.OmittedCoefficientSum

open Polynomial

example (c : Fin 1 → ℂ) : omittedCoefficientSum c 0 = 0 := by
  simp [omittedCoefficientSum]

example {n : ℕ} (k : Fin (n + 1)) : omittedCoefficientSum 0 k = 0 := by
  simp [omittedCoefficientSum]

example (c : Fin 2 → ℂ) : omittedCoefficientSum c 0 = ‖c 1‖ := by
  rw [omittedCoefficientSum, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    Finset.sum_singleton]

example (c : Fin 2 → ℂ) : omittedCoefficientSum c 1 = ‖c 0‖ := by
  rw [omittedCoefficientSum, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.sum_singleton]

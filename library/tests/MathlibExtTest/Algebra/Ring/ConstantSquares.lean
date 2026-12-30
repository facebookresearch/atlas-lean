/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Algebra.Ring.ConstantSquares

open Polynomial

variable {K : Type*} [Field K]

-- A single square descends without adding any summands.
example (h2 : (2 : K) ≠ 0) (r : FractionRing K[X]) (hr : r ^ 2 = -1) :
    ∃ a : K, a ^ 2 = -1 := by
  obtain ⟨c, hc⟩ := ConstantSquares.descend K h2 1 le_rfl (fun _ => r) (by simpa using hr)
  exact ⟨c 0, by simpa using hc⟩

-- The terms in X cancel and a zero summand is allowed. The result still has four entries.
example (h2 : (2 : K) ≠ 0) (i : FractionRing K[X]) (hi : i ^ 2 = -1) :
    ∃ c : Fin 4 → K, ∑ j, c j ^ 2 = -1 := by
  let x := algebraMap K[X] (FractionRing K[X]) X
  apply ConstantSquares.descend K h2 4 (by decide) ![x, i * x, i, 0]
  simp [Fin.sum_univ_four, mul_pow, hi]

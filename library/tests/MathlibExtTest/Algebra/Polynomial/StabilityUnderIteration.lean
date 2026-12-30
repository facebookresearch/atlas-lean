/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.StabilityUnderIteration
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial

variable {K : Type*} [Field K] [Finite K]

-- The first iterate tests the original polynomial.
example {f : K[X]} (hf : f.IsStableUnderIteration) : Irreducible f := by
  simpa only [Function.iterate_one, comp_X] using hf 1 le_rfl

-- Each successive test composes on the left by f.
example {f : K[X]} (hf : f.IsStableUnderIteration) (n : ℕ) :
    Irreducible (f.comp (f.comp^[n] X)) := by
  simpa only [Function.iterate_succ_apply'] using hf (n + 1) (Nat.succ_pos n)

example : (X : K[X]).IsStableUnderIteration := by
  intro n _
  rw [Function.iterate_fixed (show (X : K[X]).comp X = X from comp_X) n]
  exact irreducible_X

example : ¬ (1 : K[X]).IsStableUnderIteration := by
  intro h
  have h1 : Irreducible (1 : K[X]) := by
    simpa only [Function.iterate_one, comp_X] using h 1 le_rfl
  exact h1.not_isUnit isUnit_one

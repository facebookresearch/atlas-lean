/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeIdempotentDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, 0 < f x) (mean : (𝔼 x, f x) = 1)
    (idem : boolConv f f = f) : ∀ x, f x = 1 := by
  obtain ⟨H,_,_,h,_,val⟩ := (cube_idempotent_density f (fun x => (hf x).le) mean).1.mp idem
  have full x : x∈H := by by_contra ne; have := hf x; rw [val x,ite_eq_right ne] at this; linarith
  have eq x : f x=h := by rw [val,ite_eq_left (full x)]
  simp_rw [eq] at mean; rw [Fintype.expect_const] at mean; exact fun x => (eq x).trans mean

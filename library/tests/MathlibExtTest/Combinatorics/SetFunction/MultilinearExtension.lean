/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFunction.MultilinearExtension
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Tests for multilinear extensions of set functions -/

open MetaMathlibExt.SetFunction MvPolynomial MeasureTheory Finset
open scoped unitInterval

-- No coordinates: only the empty subset contributes.
example (f : Finset Empty → ℝ) (x : Empty → ℝ) :
    eval x (multilinearExtension f) = f ∅ := by
  rw [show x = (fun i => if i ∈ (∅ : Finset Empty) then (1 : ℝ) else 0) from
    funext fun i => nomatch i]
  exact eval_multilinearExtension_indicator f ∅

-- A coordinate indicator is interpolated by the corresponding variable.
example {E : Type*} [Fintype E] [DecidableEq E] (i : E) :
    multilinearExtension (fun S => if i ∈ S then 1 else 0) = X i := by
  symm
  apply multilinearExtension_unique
  · intro j
    simp only [degreeOf_X]
    split <;> simp
  · intro S
    rw [eval_X]

-- A decreasing set function has a negative marginal even at the boundary p i = 0.
example {E : Type*} [Fintype E] [DecidableEq E] (i : E) :
    HasDerivAt (fun t => eval (Function.update (fun _ : E => (0 : ℝ)) i t)
      (multilinearExtension (fun S => if i ∈ S then -2 else 3))) (-5) 0 := by
  have h := hasDerivAt_multilinearExtension
    (fun S : Finset E => if i ∈ S then -2 else 3) (fun _ => (0 : I)) i
  norm_num [integral_const] at h
  exact h

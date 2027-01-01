/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SkewQuadratureStability
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The square-root dependence of the Lipschitz error on the deficit is real.
-- A balanced law with radii 1±t has skew zero; distance to the surrogate's
-- two sites is 1-Lipschitz and its expectation on the surrogate vanishes.
open Real in
example (t : ℝ) (ht : 0<t) (small : t<1) :
    let v := ((1+t)^2+(1-t)^2)/2
    let d := ((1+t)^4+(1-t)^4)/2-v^2
    let r := sqrt v
    let f := fun z : ℝ => abs (|z|-r)
    (∀ a b,|f a-f b|≤|a-b|) ∧ f r=0 ∧ f (-r)=0 ∧
      (f (1+t)+f (1-t))/2=t ∧ d=4*t^2 := by
  intro v d r f
  have pv : 0<v := by dsimp [v]; positivity
  have pr : 0≤r := sqrt_nonneg _
  have sq : r^2=v := sq_sqrt pv.le
  have val : v=1+t^2 := by dsimp [v]; ring
  have low : 1-t≤r := (sq_le_sq₀ (sub_nonneg.mpr small.le) pr).mp (by rw [sq,val]; linarith only [ht])
  have high : r≤1+t := (sq_le_sq₀ pr (by linarith : 0≤1+t)).mp (by rw [sq,val]; linarith only [ht])
  refine ⟨?_,by simp [f,abs_of_nonneg pr],by simp [f,abs_of_nonneg pr],?_,?_⟩
  · intro a b; exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [sub_sub_sub_cancel_right]; exact abs_abs_sub_abs_le_abs_sub _ _)
  · dsimp only [f]; rw [abs_of_pos (by linarith : 0<1+t),abs_of_pos (sub_pos.mpr small),
      abs_of_nonneg (sub_nonneg.mpr high),abs_of_nonpos (sub_nonpos.mpr low)]; ring
  · dsimp only [d,v]; ring

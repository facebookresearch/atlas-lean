/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExponentialMaxHiddenSize
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two- and three-draw batches can match in mean and variance after an offset and
-- a scale change, despite the strict distinction made by the third cumulant.
open Real in
example :
    let c := 3*sqrt 5/7; let u := 3/2-c*(11/6)
    0<c ∧ u+c*(1+1/2+1/3)=3/2 ∧ c^2*(1+1/4+1/9)=5/4 ∧
      2*c^3*(1+1/8+1/27)≠2*(1+1/8) := by
  intro c u; have s := sq_sqrt (by norm_num : (0:ℝ)≤5)
  dsimp only [u,c]; refine ⟨by positivity,by ring,by nlinarith only [s],?_⟩
  intro e; have r : sqrt 5=3087/1255 := by
    nlinarith only [e,congrArg (fun x : ℝ => x*sqrt 5) s]
  rw [r] at s; norm_num at s

-- For three independent unit exponentials the density of the maximum is
-- 3e⁻ᵗ(1−e⁻ᵗ)² for t ≥ 0 and zero otherwise. The
-- corresponding three Laplace terms equal the transform of independent spacings.
example (s : ℝ) (hs : 0 ≤ s) :
    3/(s+1)-6/(s+2)+3/(s+3)=(1/(1+s))*(2/(2+s))*(3/(3+s)) := by
  have a : 0<s+1 := by linarith
  have b : 0<s+2 := by linarith
  have c : 0<s+3 := by linarith
  rw [add_comm 1 s,add_comm 2 s,add_comm 3 s]; field_simp; ring

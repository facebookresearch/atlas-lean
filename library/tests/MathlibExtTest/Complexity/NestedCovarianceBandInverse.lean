/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NestedCovarianceBandInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (y : ℕ → ℝ) (hy : ∀ i<4,y i∈Set.Ioo (0:ℝ) 1)
    (one : ∀ i<3,y i*(1-y (i+1))=((i:ℝ)+1)/5*(1-((i:ℝ)+2)/5))
    (two : ∀ i<2,y i*(1-y (i+2))=((i:ℝ)+1)/5*(1-((i:ℝ)+3)/5)) :
    y 0=1/5 ∧ y 3=4/5 := by
  let x := fun i : ℕ => ((i:ℝ)+1)/5
  have e := (nested_covariance_band_inverse 0 x y
    (by intro i hi; interval_cases i <;> constructor <;> norm_num [x]) hy (by norm_num [x])).1.mp
    ⟨fun i hi => by
      dsimp [x]; push_cast; linear_combination -(one i hi),fun i hi => by
      dsimp [x]; push_cast; linear_combination -(two i hi)⟩
  have a := (e 0 (by decide)).symm; have b := (e 3 (by decide)).symm
  norm_num [x] at a b; exact ⟨a,b⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianLocationScaleSummary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (v : I → ℝ) (pos : ∀ i,0<v i) (x y : I → ℝ)
    (ne : (∑ i,(x i)^2/v i)≠∑ i,(y i)^2/v i) :
    let L := fun m s (z : I → ℝ) => -(Fintype.card I:ℝ)*Real.log s/2-(∑ i,(z i-m)^2/v i)/(2*s)
    ¬∀ m s : ℝ,0<s → L m s x-L 0 1 x=L m s y-L 0 1 y := by
  intro L all; have both := ((gaussian_location_scale_summary v pos).1 x y).mp all
  exact ne both.2

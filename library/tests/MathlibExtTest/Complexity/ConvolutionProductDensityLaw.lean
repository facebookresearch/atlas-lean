/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConvolutionProductDensityLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g : BoolCube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (mf : (𝔼 x, f x)=1) (mg : (𝔼 x, g x)=1) (z : BoolCube n) (hz : 0 < boolConv f g z) :
    (𝔼 x, f x*g (cubeMul z x)/boolConv f g z)=1 :=
  ((convolution_product_density_law f g hf hg mf mg).2.2.2.2.2 z hz).2.1

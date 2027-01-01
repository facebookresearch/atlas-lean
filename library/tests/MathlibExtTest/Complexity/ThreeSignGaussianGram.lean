/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeSignGaussianGram
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Matrix Real

example (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (mass : a+b+c=1) :
    let u := cos (π*(a+b)); let v := cos (π*(a+c)); let z := cos (π*(b+c))
    (Matrix.det (!![1,u,v;u,1,z;v,z,1] : Matrix (Fin 3) (Fin 3) ℝ))=0 := by
  intro u v z
  have h := (three_sign_gaussian_gram a b c 0 ha hb hc le_rfl (by simpa using mass)).1
  simpa using h

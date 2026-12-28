/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianTranslateInterpolation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (u x : Fin 2 → ℝ) (v : ℝ) (pv : 0<v) (hu : Function.Injective u) (hx : StrictMono x) :
    ∃ c : Fin 2 → ℝ, (∑ j,c j*exp (-((x 0-u j)^2)/(2*v)))=0 ∧
      (∑ j,c j*exp (-((x 1-u j)^2)/(2*v)))=1 := by
  obtain ⟨c,fit,_⟩ := (gaussian_translate_interpolation 2 u x v pv hu hx).2
    (fun i => if i=0 then 0 else 1)
  exact ⟨c,by simpa using congrFun fit 0,by simpa using congrFun fit 1⟩

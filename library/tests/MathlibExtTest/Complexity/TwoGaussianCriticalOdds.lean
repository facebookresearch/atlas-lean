/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoGaussianCriticalOdds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (a v w : ℝ) (pa : 0<a) (pv : 0<v) (pw : 0<w) (wide : a^2<v) :
    let f := fun x : ℝ => exp (-((x- -a)^2)/(2*v))+w*exp (-((x-a)^2)/(2*v))
    ¬∃ x, deriv f x=0 ∧ deriv (deriv f) x=0 := by
  rintro f ⟨x,h⟩; have e := ((two_gaussian_critical_odds a v w pa pv pw).2.2 x).mp h
  nlinarith only [e.2.2,wide,sq_nonneg x]

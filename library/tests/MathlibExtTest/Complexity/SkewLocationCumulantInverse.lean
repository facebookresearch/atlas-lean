/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SkewLocationCumulantInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a d p v : ℝ) (pd : 0<d) (pp : p∈Set.Ioo (0:ℝ) 1) (mean : a+p*d=0)
    (var : v+p*(1-p)*d^2=5)
    (third : (1-p)*((-p*d)^3+3*(-p*d)*v)+p*(((1-p)*d)^3+3*(1-p)*d*v)=6)
    (fourth : (1-p)*((-p*d)^4+6*(-p*d)^2*v+3*v^2)+
      p*(((1-p)*d)^4+6*((1-p)*d)^2*v+3*v^2)=69) :
    a= -1 ∧ d=4 ∧ p=1/4 ∧ v=2 := by
  have h := (skew_location_cumulant_inverse (-1) 4 (1/4) 2 (by norm_num)
    (by constructor <;> norm_num) (by norm_num)).2.2.2 a d p v pd pp
  apply h.mp; refine ⟨?_,?_,?_,?_⟩
  · norm_num; exact mean
  · norm_num; exact var
  · norm_num; linear_combination third
  · change _-3*(v+p*(1-p)*d^2)^2=_; rw [fourth,var]; norm_num

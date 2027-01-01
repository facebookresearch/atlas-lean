/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReflectedCutErasureDistortion
import Mathlib.Tactic

open InformationTheory MeasureTheory Set

-- Unequal loss rates 1/2, 1/3 and equal rates 2/5 agree exactly at the midpoint.
example (t : ℝ) (ti : t∈Ioo (0:ℝ) 1) :
    let M := fun p q s : ℝ => (p*s*(s/2)+q*(1-s)*((1+s)/2))/(p*s+q*(1-s))
    let R := fun p q s : ℝ =>
      (∫ x in (0:ℝ)..s,(1-p)*(x-s/2)^2+p*(x-M p q s)^2)+
      ∫ x in s..1,(1-q)*(x-(1+s)/2)^2+q*(x-M p q s)^2
    (R (1/2) (1/3) t=R (2/5) (2/5) t ∧ R (1/2) (1/3) (1-t)=R (2/5) (2/5) (1-t)) ↔ t=1/2 := by
  intro M R
  apply (reflected_cut_erasure_distortion t (1/2) (1/3) (2/5) (2/5) ti (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans; norm_num

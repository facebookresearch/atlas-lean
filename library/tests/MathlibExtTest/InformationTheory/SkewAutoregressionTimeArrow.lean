/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SkewAutoregressionTimeArrow
import Mathlib.Tactic

open Finset InformationTheory

-- With coefficient −1/2 a model with the coordinates reversed cannot fit the same
-- corrected readings using any contraction, even when the two errors are dependent.
example {ι η : Type*} [Fintype ι] [Fintype η] (w x : ι → ℝ) (v u z : η → ℝ)
    (wn : ∑ i,w i=1) (vn : ∑ j,v j=1) (xc : ∑ i,w i*x i=0)
    (uc : ∑ j,v j*u j=0) (zc : ∑ j,v j*z j=0) (skew : ∑ i,w i*x i^3≠0) :
    let r : ℝ := -1/2
    let C := (∑ i,∑ j,w i*v j*(x i+u j)^2*(r*x i+z j))-(∑ j,v j*(u j^2*z j))
    let D := (∑ i,∑ j,w i*v j*(x i+u j)*(r*x i+z j)^2)-(∑ j,v j*(u j*z j^2))
    ¬∃ s k : ℝ, |s|<1 ∧ D=s*k ∧ C=s^2*k := by
  intro r C D h; obtain ⟨s,k,small,eq⟩ := h
  have law := skew_autoregression_time_arrow w x v u z r (by norm_num [r]) (by norm_num [r])
    wn vn xc uc zc skew
  exact (law.2.2.2.2.2 s k small).2 eq

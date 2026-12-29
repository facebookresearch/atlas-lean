/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairCertifiedConstantPrediction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (m v : I → ℝ) (pv : ∀ i,0≤v i)
    (i j : I) (x : ℝ) :
    (v i+v j)/2+(m i-m j)^2/4 ≤ univ.sup' univ_nonempty (fun k => v k+(x-m k)^2) := by
  obtain ⟨l,k,t,_,eq,_,top,all⟩ := pair_certified_constant_prediction m v pv
  have mid := top i j (1/2) ⟨by norm_num,by norm_num⟩; have le := (all x).1
  linarith only [mid,eq,le,sq_nonneg (x-((1-t)*m l+t*m k))]

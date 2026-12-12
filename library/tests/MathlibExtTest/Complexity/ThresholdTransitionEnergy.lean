/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdTransitionEnergy
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory

example (v : ℝ → ℝ) (cv : Continuous v) (z : v 0=0) (e : v 4=0)
    (lip : ∀ x∈Set.Icc (0:ℝ) 4,∀ y∈Set.Icc (0:ℝ) 4,|v x-v y|≤|x-y|)
    (rise : (∫ x in (0:ℝ)..4,v x)=3) : 8/3 ≤ ∫ x in (0:ℝ)..4,(v x)^2 := by
  let T := fun x : ℝ => 1*min 1 (min x (4-x))
  obtain ⟨_,cost,all⟩ := threshold_transition_energy 4 1 1 (by norm_num) (by norm_num) (by norm_num)
  have bound := (all v ⟨cv,z,e,by simpa using lip,by norm_num; exact rise⟩).1
  change (∫ x in (0:ℝ)..4,(v x-T x)^2) ≤ _ at bound
  have nn : 0≤∫ x in (0:ℝ)..4,(v x-T x)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  change (∫ x in (0:ℝ)..4,(T x)^2)=1^2*1^2*(4-4*1/3) at cost
  have val : (∫ x in (0:ℝ)..4,(T x)^2)=8/3 := cost.trans (by norm_num)
  change (∫ x in (0:ℝ)..4,(v x-T x)^2) ≤ (∫ x in (0:ℝ)..4,v x^2)-(∫ x in (0:ℝ)..4,T x^2) at bound
  linarith only [val,nn,bound]

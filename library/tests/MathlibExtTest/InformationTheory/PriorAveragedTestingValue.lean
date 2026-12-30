/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PriorAveragedTestingValue
import Mathlib.Tactic

open Finset Set MeasureTheory InformationTheory

-- A perfectly separating bit has area 1/4 under the entire prior-value curve,
-- whereas its peak value is twice that area.
example : let p := fun b : Bool => if b then (1 : ℝ) else 0
    let q := fun b : Bool => if b then (0 : ℝ) else 1
    let V := fun t : ℝ => min (1-t) t-∑ i, min ((1-t)*p i) (t*q i)
    (∫ t in (0:ℝ)..1,V t)=1/4 ∧ V (1/2)=1/2 := by
  intro p q V
  have h := prior_averaged_testing_value p q (by intro i; cases i <;> norm_num [p])
    (by intro i; cases i <;> norm_num [q]) (by intro i; cases i <;> norm_num [p,q])
    (by norm_num [p]) (by norm_num [q])
  exact ⟨h.1.trans (by norm_num [p,q]),h.2.1.trans (by norm_num [p,q])⟩

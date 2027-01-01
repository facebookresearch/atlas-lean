/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateBitPrevalenceSwitch
import Mathlib.Tactic

open InformationTheory Set

-- Symmetric groups at prevalences 1/4 and 3/4 tie. No intermediate common quota works.
example (r : ℝ) (ri : r∈Ioo (0:ℝ) 1) :
    let ok := fun f x : ℝ => 0≤x ∧ r+f-1≤x ∧ x≤r ∧ x≤f
    let v := fun x y : ℝ => (1/2)*x+(1-1/2)*y-r*(1/2)
    (∃ x y,ok (1/4) x ∧ ok (3/4) y ∧ 0≤v x y ∧ (v x y)^2/(r*(1-r))=1/12) ↔
      r=1/4 ∨ r=3/4 := by
  intro ok v; have h := (private_bit_prevalence_switch (1/4) (3/4) (1/2) (by norm_num)
    (by norm_num) (by norm_num) (by constructor <;> norm_num) r ri).2
  convert h using 1 <;> norm_num [ok,v]

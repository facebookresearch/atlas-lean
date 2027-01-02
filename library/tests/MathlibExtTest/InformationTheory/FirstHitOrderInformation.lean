/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FirstHitOrderInformation
import Mathlib.Tactic

open InformationTheory

-- For independent probes at the front of the list, a half-success probe with slope 1/2 should
-- precede a quarter-success one with slope 1/4. The advantage is 1/12 for *any* common suffix.
example (suffix : List Bool) :
    let p := fun b : Bool => if b then (1/2:ℝ) else 1/4
    let F := fun l : List Bool => l.foldr (fun i z => (p i)^2/(p i*(1-p i))+(1-p i)*z) 0
    F (true::false::suffix)-F (false::true::suffix)=1/12 := by
  intro p F
  have h := first_hit_order_information p p
    (by intro i; cases i <;> constructor <;> norm_num [p])
  exact (h.2.1 true false suffix).trans (by norm_num [p])

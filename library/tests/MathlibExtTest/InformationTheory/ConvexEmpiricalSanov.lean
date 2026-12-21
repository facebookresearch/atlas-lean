/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConvexEmpiricalSanov

open InformationTheory Real Finset Set

-- The singleton face containing the all-true type has divergence log 2 from the fair coin.
example (n : ℕ) (hn : 0 < n) := by
  classical
  let r := fun b : Bool => if b then (1:ℝ) else 0
  let A : Finset (Fin n → Bool) := {fun _ => true}
  have h := convex_empirical_sanov n hn (fun _ : Bool => (1:ℝ)/2) (by norm_num) (by norm_num)
    A {r} (convex_singleton r) (log 2)
  have z := h (by intro w hw; obtain rfl : w=(fun _ => true) := Finset.mem_singleton.mp hw
                  apply Set.mem_singleton_iff.mpr; funext b; cases b <;> simp [r,hn.ne'])
    (by rintro q hq _ _; obtain rfl := Set.mem_singleton_iff.mp hq; norm_num [r])
  exact z

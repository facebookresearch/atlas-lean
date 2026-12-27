/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeCornerFirstVisit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Filter
open scoped Topology

example :
    let step := fun (h : ℕ → ℝ) (k : ℕ) => if k=0 then 0 else
      1+(if k=0 then 0 else (k:ℝ)/2*h (k-1)+(1-(k:ℝ)/2)*h (min 2 (k+1)))
    Tendsto (fun t : ℕ => step^[t] (fun _ => (0:ℝ)) 2) atTop (𝓝 4) := by
  intro step; have limit := ((cube_corner_first_visit 2 (by decide)).2.2.2 2 le_rfl).1
  norm_num [sum_range_succ,Nat.choose] at limit
  exact limit

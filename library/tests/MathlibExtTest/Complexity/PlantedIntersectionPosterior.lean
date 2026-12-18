/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PlantedIntersectionPosterior
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (pred : Bool × Bool → Bool) (h : ∀ t, pred t = (t.1 && t.2)) :
    1/32 ≤ 2*(∑ t : Bool × Bool, (1/4:ℝ)*(1-(if t.2 then 1 else 0)) *
      |(if t.1 then 1 else 0)-1/2|) ∨
    1/32 ≤ 2*(∑ t : Bool × Bool, (1/4:ℝ)*(1-(if t.1 then 1 else 0)) *
      |(if t.2 then 1 else 0)-1/2|) := by
  apply planted_intersection_posterior (fun _ => 1/4) (fun t => if t.1 then 1 else 0)
    (fun t => if t.2 then 1 else 0) _ _ _ _ _ _ _ pred
  all_goals first | intro t; cases t.1 <;> cases t.2 <;> norm_num | norm_num [Fintype.sum_prod_type,Fintype.sum_bool,h]

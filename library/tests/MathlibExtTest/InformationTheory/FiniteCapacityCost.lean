/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteCapacityCost

open InformationTheory

-- Two input costs and a noiseless deterministic channel: feasibility includes the lower endpoint.
example := finite_capacity_cost (fun x y : Bool => if x = y then 1 else 0)
  (by intros; split <;> norm_num) (by simp) (fun x => if x then 3 else 1)

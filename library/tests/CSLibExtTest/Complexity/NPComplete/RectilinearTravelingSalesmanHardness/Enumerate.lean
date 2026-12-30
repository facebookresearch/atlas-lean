/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Enumerate

/-! # Forward and return offsets and a padded clause row -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes Emit

example (b : Bool) : returning b 12 0 2 =
    active b 2568 1 0 none ++ active b 3420 0 1 none := by
  unfold returning
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
    List.range_one, List.flatMap_singleton]

example : depth 2 = 4260 := by decide

example :
    let p := circuit 2 [some true] [[none, some false]]
    points 2 2 (fun i j => if i = j then some (decide (i = 0)) else none) =
      field p.gates p.signals := by
  apply points_eq 2 [some true] [[none, some false]]
  decide +kernel

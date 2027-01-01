/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.WeakOrderRobustComparisonAudits
public meta import CSLibExt.Complexity.BooleanFunctions.WeakOrderRobustComparisonAudits

open OrderAudit
example : Same (fun b => if b then (4:Int) else 2) (fun b => if b then (7:Int) else 0)
    false true := by
  unfold Same; decide
example : ¬Same (fun _ : Bool => (0:Int)) (fun b => if b then (1:Int) else 0)
    false true := by
  unfold Same; decide

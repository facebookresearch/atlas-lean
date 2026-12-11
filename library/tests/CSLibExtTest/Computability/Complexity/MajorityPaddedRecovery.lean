/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.MajorityPaddedRecovery
public meta import CSLibExt.Computability.Complexity.MajorityPaddedRecovery

open MajorityRecovery
private def oracle (f : Bool → Nat → Bool) := decide (4 ≤
  ((List.range 4).filter (f false)).length + ((List.range 4).filter (f true)).length)
#guard search (query 4 oracle (fun i => i != 2)) 3 0 == 3
#guard search (query 4 oracle (fun _ => false)) 3 0 == 0
#guard search (query 4 oracle (fun _ => true)) 3 0 == 4
#guard query 4 oracle (fun i => i == 1) 1
#guard !query 4 oracle (fun _ => true) 5

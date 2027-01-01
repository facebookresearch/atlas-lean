/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CheckpointFailureReplayAliases
public meta import CSLibExt.Computability.Machines.CheckpointFailureReplayAliases

-- (1,4,1) and (2,2,2) have equal span and each single loss is four; the joint losses differ.
#guard let work := fun (a : ℚ) => a*(a-1)/2
  work (1+4)-work 1-work 4 == work (2+2)-work 2-work 2 &&
    work 6-work 1-work 4-work 1 != work 6-work 2-work 2-work 2

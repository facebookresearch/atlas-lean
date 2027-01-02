/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.BirthCounterMeanTrajectoryInverse
public meta import CSLibExt.Algorithms.Lean.Probability.BirthCounterMeanTrajectoryInverse

open BirthTrace
#guard run (fun i => if i=0 then 1 else 0) (fun i => i) 3 0 == 1

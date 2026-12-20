/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RecordedBranchBornWeights
public meta import MathlibExt.Complexity.RecordedBranchBornWeights

open RecordedBranch
example : sector id (fun _ : Bool => (1:ℂ)) true false=0 := by simp [sector, Set.indicator]
example : mass (fun _ : Bool => true) (fun _ => (1:ℂ)) false=0 := by
  simp [mass, BornRegisters.weight, sector, Set.indicator]
example := defer id (fun b : Bool => if b then (1:ℂ) else 0) (fun _ _ => 1)

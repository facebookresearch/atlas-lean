/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.AdjacentSweepTagMeanCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.AdjacentSweepTagMeanCalibration

open SweepMean
#guard report 0 [1/2,1/3] == [2/3,5/3]
#guard decode 0 [2] == none

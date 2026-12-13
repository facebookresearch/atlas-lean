/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.UnorientedUnanimityHiddenStartCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.UnorientedUnanimityHiddenStartCalibration

import Mathlib.Tactic
open BlindUnanimity
example : readout (1/3) 1 0 1 0=5/9 := by norm_num [readout,agree]
example (j : ℕ) : readout (1/2) 2 1 1 j=readout (1/2) 1 1 0 j := by
  simp [readout,agree,pow_add]; ring

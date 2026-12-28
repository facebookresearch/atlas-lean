/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SwitchingRetryReplicaTwoFitLaw
public meta import CSLibExt.Algorithms.Lean.Probability.SwitchingRetryReplicaTwoFitLaw

import Mathlib.Tactic
open RetryPhase
example : copies (1/4) (2/3) (2/5) 2=7/24 := by norm_num [copies]
example : serial (1/3) (3/4) (11/14) (3/5) 2=95/336 := by norm_num [serial,live]

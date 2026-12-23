/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.HiddenRetryDepthDilationFibers
public meta import CSLibExt.Algorithms.Lean.Probability.HiddenRetryDepthDilationFibers

import Mathlib.Tactic
open RetryDilations Finset
example (j : ℕ) : reading {2,4} (fun _ => 1/2) (1/2) 1 0 j =
    reading {1,2} (fun _ => 1/2) (1/4) 1 0 j := by
  norm_num [reading,sum_pair]

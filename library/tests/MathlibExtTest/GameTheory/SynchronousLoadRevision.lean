/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SynchronousLoadRevision
import Mathlib.Tactic

open MathlibExt.InformationTheory.RandomFlatOutputError

example : binMean (1 / 2) 2 (fun j => (2 - 2 * (j : ℝ)) ^ 2)=2 := by
  norm_num [binMean, atom, Finset.sum_range_succ]

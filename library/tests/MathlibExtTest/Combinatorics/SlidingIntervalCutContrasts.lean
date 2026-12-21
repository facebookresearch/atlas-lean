/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SlidingIntervalCutContrasts
import Mathlib.Tactic

/-! # Labeled interval-cut slides on an ordered layout

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, cut weight and random cuts, pp. 31–32. Vadhan defines the cut score on a vertex set. The slide measurements, local recovery identity and orbit ambiguity are derived here. -/

open MathlibExt.Combinatorics.SlidingIntervalCutContrasts
example : cut (fun (_ _ : Bool) ↦ (2:ℝ)) {true} = 2 := by
  norm_num [cut,Finset.sum_filter,Fintype.sum_bool]

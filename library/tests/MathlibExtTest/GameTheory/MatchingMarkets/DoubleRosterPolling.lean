/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.DoubleRosterPolling
import Mathlib.Tactic

open MathlibExt.GameTheory.DoubleRosterPolling

example : receipts 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) (fun i j => decide (i=j))=1 := by
  norm_num [receipts]

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdLogOddsWindow
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := threshold_log_odds_window id (a := 1/4) (b := 3/4) (m := 1/2) (e := 1/4)
  (c := 1) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩ rfl rfl
  (by norm_num) (strictMono_id.strictMonoOn _) continuous_id.continuousOn
  differentiable_id.differentiableOn (by norm_num) (by norm_num)

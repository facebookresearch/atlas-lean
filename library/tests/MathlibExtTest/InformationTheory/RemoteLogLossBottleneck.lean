/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RemoteLogLossBottleneck

open InformationTheory Finset Real

-- The relevance/loss equivalence at a one-bit representation budget for correlated binary data.
example := (remote_log_loss_bottleneck (W := Bool)
  (fun x y : Bool => if x = y then (3 : ℝ) / 8 else 1 / 8)
  (by intros; split <;> norm_num) (by norm_num) (log 2) (log 2 / 2)).2.2

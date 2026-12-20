/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SparseZChannelCost

open InformationTheory Real Set Filter
open scoped Topology

-- Fair insertion noise gives exactly log 2 nats per unit cost in the sparse limit.
example : Tendsto (fun t : ℝ => (binEntropy (1/2+(1-1/2)*t) - (1-t)*binEntropy (1/2))/t)
    (𝓝[>] 0) (𝓝 (log 2)) := by
  have h := (sparse_z_channel_cost (1/2) (by constructor <;> norm_num)).2.1
  simpa only [one_div, log_inv, neg_neg] using h

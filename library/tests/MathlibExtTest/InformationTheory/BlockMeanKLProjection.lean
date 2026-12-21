/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BlockMeanKLProjection

open InformationTheory Real Set

-- The block projection also works for a disconnected allowed set (no convexity is used).
example := (block_mean_kl_projection 3 (by decide) (fun _ : Bool => (1 : ℝ) / 2)
  (fun b => if b then (1 : ℝ) else 0) (by norm_num) (by norm_num) ({0, 1} : Set ℝ)).2

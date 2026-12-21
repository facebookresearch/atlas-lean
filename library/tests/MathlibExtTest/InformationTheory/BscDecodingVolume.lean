/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BscDecodingVolume

open InformationTheory Finset

-- Decoder regions covering at least a radius-one ball's mass at length three need four words.
example {M : Type*} [Fintype M] [DecidableEq M] (f : M → Fin 3 → Bool)
    (g : (Fin 3 → Bool) → M) := by
  have h := bsc_decoding_volume 3 1 (d := (1 : ℝ) / 4) (by norm_num) (by norm_num) f g
  norm_num [sum_range_succ] at h
  exact h

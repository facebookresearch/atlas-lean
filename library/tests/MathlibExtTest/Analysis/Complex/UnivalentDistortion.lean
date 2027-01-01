/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentDistortion
import Mathlib.Tactic.NormNum

open Metric Set
open MathlibExt.Analysis.UnivalentClassSShared

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) : ‖deriv (deriv f) 0‖ ≤ 4 := by
  simpa [hf.2.2.2] using Complex.norm_preSchwarzian_le hf.1 hf.2.1 (mem_ball_self zero_lt_one)

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) {a : ℂ} (ha : ‖a‖ = 1 / 3) :
    ‖deriv f a / f a‖ ≤ 18 := by
  have h := Complex.norm_logDeriv_le_of_normalizedUnivalent hf
    (mem_ball_zero_iff.mpr (ha.trans_lt (by norm_num))) ha.ge
  norm_num [ha] at h ⊢
  exact h

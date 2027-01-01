/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateBitMixerObstructions
import Mathlib.Tactic

/-! # One-parameter affine calibration of finitely many real pairs

Source: Mikhail Lavrov, *Lecture 20: Fourier–Motzkin Elimination*, Math 482: Linear Programming,
University of Illinois at Urbana-Champaign, March 13, 2020, §2.1 (pp. 1–2),
<https://misha.fish/archive/docs/482-spring-2020/lecture20.pdf>. -/

open MathlibExt.Probability.PrivateBitMixerObstructions
namespace PrivateBitMixerObstructionsTest
-- Two opposite pairs: the equal-weight combination of each is zero.
example : AffineMap.lineMap (1/4 : ℝ) (-1/4) (1/2 : ℝ) = 0 ∧
    AffineMap.lineMap (-1/4 : ℝ) (1/4) (1/2 : ℝ) = 0 := by
  norm_num [AffineMap.lineMap_apply_ring]
end PrivateBitMixerObstructionsTest

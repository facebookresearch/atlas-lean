/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeHarmonicJumpDiffusionFit
import Mathlib.Tactic

open InformationTheory Real Set

-- The endpoint jump size pi is permitted: attenuations 7, 4 and 15 identify
-- Gaussian variance two and rate three, with no small-jump approximation.
example (v r a : ℝ) (vn : 0≤v) (rp : 0<r) (ai : a∈Ioc (0:ℝ) π)
    (x : v/2+r*(1-cos a)=7) (y : 2*v+r*(1-cos (2*a))=4)
    (z : 9*v/2+r*(1-cos (3*a))=15) : v=2 ∧ r=3 ∧ a=π := by
  have f := ((three_harmonic_jump_diffusion_fit 7 4 15 (by norm_num)).1 v r a).mp
    ⟨vn,rp,ai,by simpa using x,by convert y using 1; ring,by convert z using 1; ring⟩
  convert f.2 using 1 <;> norm_num

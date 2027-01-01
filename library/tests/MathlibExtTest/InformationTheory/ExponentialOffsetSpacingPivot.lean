/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialOffsetSpacingPivot
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- For three observations in the independent, common-positive-rate exponential-spacing model, with
-- nonnegative starting coordinate, a standardized offset interval of width one has coverage 3/4
-- exactly when it starts at pivot coordinate zero.
example (rate a : ℝ) (rp : 0 < rate) (ha : 0 ≤ a) :
    let L := fun t : ℝ => Nat.rec (motive := fun _ => ℝ → ℝ) (fun z : ℝ => exp (-rate*t*z))
      (fun _ prior z => ∫ x : ℝ in Ioi 0,rate*exp (-rate*x)*prior (z+x)) 2 0
    L a-L (a+1)=3/4 ↔ a=0 := by
  intro L
  have cert := exponential_offset_spacing_pivot 1 rate rp
  have zero := cert.2.1 0 le_rfl; have one := cert.2.1 1 (by norm_num)
  have eq := (cert.2.2 a 1 ha (by norm_num)).2
  change L a-L (a+1)=L 0-L 1 ↔ a=0 at eq
  change L 0=_ at zero; change L 1=_ at one
  rw [zero,one] at eq; norm_num at eq; exact eq

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannTail

/-!
# Triangular area

For the constant unit field and Lebesgue measure on the unit interval,
the integral of the pairing with the later integral is one half.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example : (∫ t in Ioo 0 1, later (volume.restrict (Ioo 0 1)) (fun _ => (1 : ℝ)) t) = 1 / 2 := by
  have h := integral_inner_later (μ := volume.restrict (Ioo 0 1)) (integrable_const (1 : ℝ))
  norm_num [Real.volume_real_Ioo] at h
  linarith

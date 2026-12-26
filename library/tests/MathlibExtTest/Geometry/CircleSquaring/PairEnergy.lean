/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.CircleSquaring.PairEnergy

/-! # Tests of the torus energy estimate -/

open MeasureTheory MathlibExt.Geometry.CircleSquaring

example (A : Set Torus) (hA : MeasurableSet A) :
    (∫ g, energy 2 A g) ≤ 1 / 1024 := by
  exact (energy_estimate (L := 2) (by decide) hA).2.trans (by norm_num)

example (g : Axes) (f : Torus → ℝ) (x : Torus) :
    avg 3 g (fun y => f y - f x) x = avg 3 g f x - f x :=
  avg_sub_const (by decide) _ _ _ _

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SpeciesTreeDensityT3

open Domains.Biology.Phylogenetics.SpeciesTree
open MeasureTheory ProbabilityTheory Set Real

-- On the axis, the sign in the second expression is exactly zero.
example : t3Statistic (π / 4) (0, -1) = 0 := by
  norm_num [t3Statistic, Real.sign]

-- Reflection in the vertical axis preserves the statistic even with a negative ordinate.
example : t3Statistic (π / 4) (-1, -2) = t3Statistic (π / 4) (1, -2) := by
  norm_num [t3Statistic, Real.sign]
  ring_nf

-- Zero shift and the boundary discount still give a law with no mass at zero.
example :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (t3Statistic (t3Angle 1)) (Iic 0) = 0 := by
  have ha : t3Angle 1 ∈ Ioo 0 (π / 2) := by
    unfold t3Angle
    exact ⟨arctan_pos.mpr (by norm_num), arctan_lt_pi_div_two _⟩
  rw [t3_map_eq 0 ha, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic, Ioc_self,
    Measure.restrict_empty, lintegral_zero_measure]

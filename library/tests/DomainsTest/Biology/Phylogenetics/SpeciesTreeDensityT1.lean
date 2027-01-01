/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SpeciesTreeDensityT1

open Domains.Biology.Phylogenetics.SpeciesTree
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

-- A negative second coordinate contributes its square. At zero it contributes nothing.
example : t1Statistic (3, -4) = 25 ∧ t1Statistic (3, 0) = 9 ∧ t1Statistic (3, 4) = 9 := by
  norm_num [t1Statistic, Real.sign]

example : t1Law (normalMean 8 (Real.exp (-0))) =
    ENNReal.ofReal (1 / 2) • chiSquareMeasure 1 + ENNReal.ofReal (1 / 2) • chiSquareMeasure 2 := by
  simpa using t1Law_boundary 8

example : t1Law 2 (Iic 0) = 0 := by
  rw [t1Law_eq, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rw [inter_comm, Ioi_inter_Iic, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]

example : Tendsto (fun t => t1Law (normalMean 8 (Real.exp (-t))) (Ioi 3)) atTop
    (𝓝 (chiSquareMeasure 1 (Ioi 3))) :=
  (t1Law_tendsto measurableSet_Ioi).comp (normalMean_tendsto (by decide : 0 < 8))

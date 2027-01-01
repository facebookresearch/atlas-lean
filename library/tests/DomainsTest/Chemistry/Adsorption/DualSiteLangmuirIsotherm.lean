/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Adsorption.DualSiteLangmuirIsotherm
import Mathlib.Tactic.NormNum

/-!
# Checks for dual-site Langmuir adsorption

Sites with capacity–affinity pairs $(2,3)$ and $(5,1)$ have different occupancies at
unit pressure. A second example keeps the capacities but gives the sites equal affinities.
-/

open Domains.Chemistry.Adsorption.DualSiteLangmuirIsotherm
open Domains.Chemistry.Adsorption.LangmuirIsotherm Filter Topology

private theorem zero_loading : dualSiteLangmuir 2 3 5 1 0 = 0 := by
  simp [dualSiteLangmuir]

private theorem unit_pressure_loading : dualSiteLangmuir 2 3 5 1 1 = 4 := by
  norm_num [dualSiteLangmuir, langmuirLoading, langmuirCoverage]

private theorem increasing_from_zero : dualSiteLangmuir 2 3 5 1 0 < dualSiteLangmuir 2 3 5 1 1 :=
  dualSiteLangmuir_strictMonoOn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Ici]) (by norm_num [Set.mem_Ici]) (by norm_num)

private theorem saturation : Tendsto (dualSiteLangmuir 2 3 5 1) atTop (𝓝 7) := by
  convert tendsto_dualSiteLangmuir_atTop 2 5 (K₁ := 3) (K₂ := 1) (by norm_num) zero_lt_one
    using 1
  norm_num

private theorem henry_constant : HasDerivAt (dualSiteLangmuir 2 3 5 1) 11 0 := by
  convert hasDerivAt_dualSiteLangmuir_zero 2 3 5 1 using 1
  norm_num

private theorem equal_affinity_loading (P : ℝ) :
    dualSiteLangmuir 2 2 5 2 P = langmuirLoading 7 2 P := by
  rw [dualSiteLangmuir_same_affinity]
  norm_num [langmuirLoading, langmuirCoverage]

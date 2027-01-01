/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.MicrosphereSurfaceCoverage
import Mathlib.Tactic.NormNum

/-!
# Percentage scale and endpoints of microsphere coverage
-/

namespace DomainsTest.Biology.Biochemistry.MicrosphereSurfaceCoverage

open Domains.Biology.Biochemistry.MicrosphereSurfaceCoverage

example : microsphereSurfaceCoveragePercent ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ = 25 := by
  norm_num [microsphereSurfaceCoveragePercent]

example (s : Set.Ioi (0 : ℝ)) :
    microsphereSurfaceCoveragePercent s ⟨0, le_rfl, (Set.mem_Ioi.mp s.property).le⟩ = 0 :=
  (microsphereSurfaceCoveragePercent_eq_zero_iff _ _).mpr rfl

example (s : Set.Ioi (0 : ℝ)) :
    microsphereSurfaceCoveragePercent s ⟨s.val, (Set.mem_Ioi.mp s.property).le, le_rfl⟩ = 100 :=
  (microsphereSurfaceCoveragePercent_eq_hundred_iff _ _).mpr rfl

end DomainsTest.Biology.Biochemistry.MicrosphereSurfaceCoverage

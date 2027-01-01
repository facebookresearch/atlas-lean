/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DihedralNormalSubgroupDivisorSums

open MetaMathlibExt Filter Asymptotics

-- At n = 6 the rotation subgroups have total order 12, and the others add 24.
open Classical in
example : (∑ H : Subgroup (DihedralGroup 6) with H.Normal, Nat.card H) = 36 := by
  obtain ⟨h, _⟩ := parity_separated_normal_subgroup_divisor_sums_of_dihedral_groups
  exact (h 6 (by decide)).trans (by decide)

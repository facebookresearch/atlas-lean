/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AMR37Problem2

/-!
# An acute tetrahedron containing the center of the cube
-/

namespace MathlibExtTest.Geometry.AMR37Problem2

open MathlibExt.Geometry.AMR37Problem2Wanted

example : ∃ v : Fin 4 → Point3, IsAcuteTetrahedron v ∧ Set.range v ⊆ stdCube ∧
    WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ)) ∈ tetraHull v := by
  obtain ⟨n, t, ht, ha⟩ := conjecture_holds
  have hc : WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ)) ∈ stdCube := by
    intro i
    change (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1
    norm_num
  rw [← ht.2.2.1, Set.mem_iUnion] at hc
  obtain ⟨i, hi⟩ := hc
  exact ⟨t i, ha i, fun _ hp => ht.2.1 i _ hp, hi⟩

end MathlibExtTest.Geometry.AMR37Problem2

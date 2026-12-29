/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KrophollerGroup.CohomologicalDimension

/-! # Tests for the Kropholler group and its rational cohomological dimension -/

namespace KrophollerGroupTest

open MathlibExt.GroupTheory.KrophollerGroup
open MathlibExt.GroupTheory.CohomologicalDimensionJustNonPolycyclicKourovka12Problem41Wanted
open scoped commutatorElement

-- Powers of the golden ratio with positive and negative exponents.
example : omegaPow 5 = (3, 5) := rfl
example : omegaPow (-2) = (2, -1) := rfl
example : omegaPow (-2) + omegaPow (-1) = omegaPow 0 := rfl

-- The two twist relations.
example : genT * genX * genT⁻¹ = genY := genT_genX
example : genT * genY * genT⁻¹ = genX * genY := genT_genY

-- The action on the sites: `x`, `y` and `t` at the level two.
example : genX • (⟨2, (0, 0)⟩ : Site) = ⟨2, (1, 1)⟩ := genX_smul _
example : genY • (⟨2, (0, 0)⟩ : Site) = ⟨2, (1, 2)⟩ := genY_smul _
example : genT • (⟨2, (0, 0)⟩ : Site) = ⟨1, (0, 0)⟩ := genT_smul _

-- The commutator of `x` and `y` fixes every site, but it is a nontrivial element: far from the
-- origin it exchanges the two sheets of the cover of radius zero.
example (p : Site) : ⁅genX, genY⁆ • p = p :=
  torsionGroup_smul (Subgroup.commutator_mem_commutator genX_mem genY_mem) p

example : ⁅genX, genY⁆ ≠ 1 := by
  intro h
  let p : Cover := ⟨0, 0, (4, 0), 0⟩
  have hp : probe 0 0 • p = p.flip := probe_smul 0 0 p (by norm_num [p, size, realEmb, conjEmb])
  rw [show probe 0 0 = 1 by simp [probe, h], one_smul] at hp
  exact absurd (congrArg Cover.sheet hp) (by decide)

-- The generator `t` has infinite order.
example (n : ℤ) (h : genT ^ n = 1) : n = 0 := by
  have := congrArg (fun g => (g • origin).level) h
  simpa [genT_zpow_smul, origin] using this

-- The main theorem, unpacked in degrees four and five.
example : ∃ M : Rep ℚ KrophollerGroup, Nontrivial (groupCohomology M 4) :=
  rationalCohomologicalDimensionEqFour_holds.1

example (M : Rep ℚ KrophollerGroup) : Subsingleton (groupCohomology M 5) :=
  rationalCohomologicalDimensionEqFour_holds.2 M 5 (by norm_num)

end KrophollerGroupTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.DiscontinuousAction
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Order

/-!
# Tests for discontinuous group actions

Left multiplication of a group on itself with the discrete topology is discontinuous: the
stabilizers are trivial and the singletons are open. The trivial action of `ℤ` on a point is not:
the stabilizer of the point is all of `ℤ`, which is infinite.
-/

open scoped Pointwise

namespace MathlibExtTest.Topology.Algebra.DiscontinuousAction

-- Left multiplication on a discrete group is discontinuous.
example (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    MulAction.IsDiscontinuous G G := by
  intro y
  have hstab : MulAction.stabilizer G y = ⊥ := by
    ext g
    simp [MulAction.mem_stabilizer_iff]
  refine ⟨?_, {y}, isOpen_discrete _, rfl, fun g hg => ?_⟩
  · rw [hstab]
    infer_instance
  · have hne : g * y ≠ y := fun h => hg (MulAction.mem_stabilizer_iff.mpr h)
    simp [Set.smul_set_singleton, Ne.symm hne]

-- The trivial action of `ℤ` on a point is not discontinuous.
example : ¬ MulAction.IsDiscontinuous (Multiplicative ℤ) PUnit := by
  intro h
  obtain ⟨hfin, -⟩ := h PUnit.unit
  have htop : MulAction.stabilizer (Multiplicative ℤ) PUnit.unit = ⊤ := by
    ext g
    simp [MulAction.mem_stabilizer_iff]
  rw [htop] at hfin
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  exact not_finite (Multiplicative ℤ)

end MathlibExtTest.Topology.Algebra.DiscontinuousAction

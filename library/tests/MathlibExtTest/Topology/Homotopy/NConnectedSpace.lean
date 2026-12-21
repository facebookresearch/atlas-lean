/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.NConnectedSpace
import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests of homotopical connectivity
-/

open Topology

namespace MathlibExtTest.NConnectedSpace

-- Quantification over all basepoints must not make the predicate true for an empty space.
example (n : ℕ) : ¬ IsNConnectedSpace n Empty := fun h ↦ h.1.elim Empty.elim

-- A real vector space is connected through every degree, not just through degree one.
example (n : ℕ) : IsNConnectedSpace n ℝ :=
  ⟨⟨0⟩, fun x _ _ ↦ subsingleton_homotopyGroup_of_module ℝ x⟩

-- The additive circle is path-connected, but its nonzero winding numbers obstruct 1-connectivity.
example : IsNConnectedSpace 0 (AddCircle (1 : ℝ)) ∧ ¬ IsNConnectedSpace 1 (AddCircle (1 : ℝ)) := by
  have hpc : PathConnectedSpace (AddCircle (1 : ℝ)) :=
    QuotientAddGroup.mk_surjective.pathConnectedSpace (AddCircle.continuous_mk' 1)
  refine ⟨IsNConnectedSpace.zero_iff.mpr hpc, fun h ↦ ?_⟩
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := HomotopyGroup.pi1EquivFundamentalGroup.trans
    (AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))).toEquiv
  have hs := e.subsingleton_congr.mp (h.2 0 1 le_rfl)
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hs.elim (Multiplicative.ofAdd (0 : ℤ))
    (Multiplicative.ofAdd (1 : ℤ)))

-- Higher connectivity recovers the standard simple-connectivity predicate.
example {X : Type*} [TopologicalSpace X] (h : IsNConnectedSpace 3 X) : SimplyConnectedSpace X :=
  IsNConnectedSpace.one_iff.mp (h.of_le (by decide : 1 ≤ 3))

end MathlibExtTest.NConnectedSpace

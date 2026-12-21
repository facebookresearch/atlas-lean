/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SuspensionHomomorphism
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct

/-!
# Tests of cubical suspension
-/

open Topology ReducedSuspension HomotopyGroup
open scoped unitInterval Topology.Homotopy

namespace MathlibExtTest.SuspensionHomomorphism

-- Both ends of both meridians coincide; only the non-basepoint meridian has an uncollapsed
-- midpoint. In particular this cannot be the unreduced suspension with two different poles.
example : ∃ t : I, proj false (0, true) = proj false (1, true) ∧
    proj false (t, false) = point false ∧ proj false (t, true) ≠ point false := by
  refine ⟨⟨1 / 2, by constructor <;> norm_num⟩, ?_, ?_, ?_⟩
  · apply (proj_eq_iff ..).mpr; tauto
  · exact (proj_eq_point_iff ..).mpr (.inr (.inr rfl))
  · intro he; have h := (proj_eq_point_iff false _ true).mp he
    norm_num [Subtype.ext_iff] at h

-- The explicit circle-smash quotient has the same source topology as the compactly generated
-- product whenever X is compactly generated: the circle factor is compact Hausdorff.
example {X : Type} [TopologicalSpace X] [CompactlyGeneratedSpace X] (x : X) :
    ∃ q : C(UnitAddCircle × X, ReducedSuspension x),
      (inferInstance : TopologicalSpace (ReducedSuspension x)) = TopologicalSpace.coinduced q
        (TopologicalSpace.compactlyGenerated.{0} (UnitAddCircle × X)) ∧
      ∀ a, q a = point x ↔ a.1 = 0 ∨ a.2 = x := by
  obtain ⟨q, hq, _, _, hb⟩ := exists_circleSmashProjection x
  have : CompactlyGeneratedSpace (UnitAddCircle × X) :=
    uCompactlyGeneratedSpace_prod_of_locallyCompact_left
  refine ⟨q, ?_, hb⟩
  rw [← eq_compactlyGenerated.{0} (X := UnitAddCircle × X)]
  exact hq.isCoinducing.eq_coinduced

-- The construction iterates; the second suspension sends the first suspension of a class to
-- the twice-suspended representative in the correct degree.
example {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) (p : Ω^ (Fin (n + 1)) X x) :
    suspensionHom (n + 1) (point x) (suspensionHom n x ⟦p⟧) =
      ⟦suspendCube (suspendCube p)⟧ := by rw [suspensionHom_mk, suspensionHom_mk]

end MathlibExtTest.SuspensionHomomorphism

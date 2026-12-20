/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SuspensionLoop
import MathlibExt.Topology.Homotopy.SuspensionHomomorphism

/-!
# Tests for the suspension-loop bijection
-/

open ContinuousMap Topology ReducedSuspension

namespace MathlibExtTest.SuspensionLoop

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] (x : X) (k : K)

-- Equality means homotopy relative to the marked point, not free homotopy.
example (f g : {f : C(X, K) // f x = k}) :
    (Quotient.mk _ f : BasedHomotopyClasses x k) = Quotient.mk _ g ↔
      f.val.HomotopicRel g.val {x} := Quotient.eq

-- Use the library's cylinder model, rather than requesting a quotient from the caller.
private noncomputable def cylinderEquiv :
    BasedHomotopyClasses (point x) k ≃ BasedHomotopyClasses x (Path.refl k) := by
  refine suspensionLoopEquivOfQuotient x (point x) k
    ⟨proj x, (isQuotientMap_proj x).continuous⟩ (isQuotientMap_proj x) (proj_eq_point_iff x) ?_
  intro a b h
  exact ((proj_eq_iff x a b).mp h).imp_right fun h ↦ (proj_eq_point_iff x _ _).mpr h.1

-- The identity of the reduced suspension corresponds to the meridian family.
example : cylinderEquiv x (point x) (Quotient.mk _ ⟨ContinuousMap.id _, rfl⟩) =
    Quotient.mk _ ⟨meridian x, meridian_base x⟩ := rfl

-- In particular the constant map gives the constant family of constant loops.
example : cylinderEquiv x k (Quotient.mk _ ⟨ContinuousMap.const _ k, rfl⟩) =
    Quotient.mk _ ⟨ContinuousMap.const _ (Path.refl k), rfl⟩ := rfl

end MathlibExtTest.SuspensionLoop

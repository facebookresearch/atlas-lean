/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SpatiotemporalUltrafilterLift

/-! # Tests for the ultrafilter lift of a topological temporal model -/

namespace Cslib.Modal.Spatiotemporal.UltrafilterLiftTests

attribute [local instance] ultrafilterLiftTopology

variable {Atom : Type} {Time : Type} {X : Type} [TopologicalSpace X]

-- The interior of a variable: membership in the lift is membership of the interior in `M`.
example (M : Model Atom Time X) (a : Atom) (w : Time) (x : Ultrafilter X) :
    x ∈ M.ultrafilterLift.region (.interior (.atom a)) w ↔ interior (M.valuation a w) ∈ x :=
  M.mem_ultrafilterLift_region_iff (τ := .interior (.atom a)) trivial w x

-- Next of a complement lies in the fragment, and the lift preserves its membership.
example (M : Model Atom Time X) (a : Atom) (w : Time) (x : Ultrafilter X) :
    x ∈ M.ultrafilterLift.region (.unary .next (.compl (.atom a))) w ↔
      M.region (.unary .next (.compl (.atom a))) w ∈ x :=
  M.mem_ultrafilterLift_region_iff (τ := .unary .next (.compl (.atom a)))
    (And.intro (Or.inr rfl) trivial) w x

-- The lift keeps the time flow of the model.
example (M : Model Atom Time X) : M.ultrafilterLift.flow = M.flow := rfl

-- The relation on ultrafilters is reflexive and transitive.
example (x : Ultrafilter X) : ultrafilterInteriorRel x x := ultrafilterInteriorRel_refl x

example {x y z : Ultrafilter X} (hxy : ultrafilterInteriorRel x y)
    (hyz : ultrafilterInteriorRel y z) : ultrafilterInteriorRel x z :=
  ultrafilterInteriorRel_trans hxy hyz

-- Open sets of the lifted topology are closed upward under the relation.
example (S : Set (Ultrafilter X)) (hS : IsOpen S) {x y : Ultrafilter X} (hx : x ∈ S)
    (hxy : ultrafilterInteriorRel x y) : y ∈ S :=
  hS x hx y hxy

end Cslib.Modal.Spatiotemporal.UltrafilterLiftTests

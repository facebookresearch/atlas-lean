/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.Geometry.CATZeroSpaceSharedDefs

/-!
# CAT(0) groups

A CAT(0) group is a group with a geometric action on a proper CAT(0) metric space: the action is
isometric, properly discontinuous, and cocompact.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Definitions I.8.1–2, Remark I.8.3(1), and Exercise I.8.4(1).
-/

@[expose] public section

namespace MathlibExt.GroupTheory

universe u

open MathlibExt.Geometry.CATZeroSpaceShared

/-- An action is cocompact if the translates of some compact set cover the whole space.

Source: M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
Definition I.8.1. -/
def IsCocompactSMul (G X : Type*) [TopologicalSpace X] [SMul G X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, x ∈ (fun y ↦ g • y) '' K

/-- **CAT(0) group.** A group is a CAT(0) group if it has an action on some proper CAT(0) metric
space that is isometric, properly discontinuous, and cocompact.

Here CAT(0) means a nonempty geodesic space satisfying the Berg--Nikolaev four-point condition.
`ProperlyDiscontinuousSMul` uses the compact-set formulation: for every pair of compact sets `K`
and `L`, only finitely many group elements have a translate of `K` meeting `L`; on a proper metric
space this is equivalent to the bounded-set formulation. Cocompactness means that every point lies
in a translate of one compact set. For an action satisfying these conditions, properness of the
space is automatic by Bridson--Haefliger, Exercise I.8.4(1).

Source: M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
Definition I.8.2 and Remark I.8.3(1). -/
def IsCATZeroGroup (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X) (_ : MulAction G X),
    IsCATZero X ∧ IsIsometricSMul G X ∧ ProperlyDiscontinuousSMul G X ∧ IsCocompactSMul G X

end MathlibExt.GroupTheory

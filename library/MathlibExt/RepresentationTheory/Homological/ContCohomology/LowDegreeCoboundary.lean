/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Degree-one continuous coboundaries

For a topological representation `X` and a coefficient element `x : X` whose
orbit map `g ↦ g • x` is continuous, this file constructs the corresponding
homogeneous zero-cochain.  Its differential is packaged as a continuous
degree-one cocycle, and its class in continuous `H¹` is zero.  Consequently,
two continuous one-cocycles differing by this explicit coboundary determine
the same cohomology class.

The orbit-continuity hypothesis is essential: Mathlib's `TopRep` requires each
individual action map on the coefficient module to be continuous, but does not
assume continuity of the action in the group variable.

No inhomogeneous-cochain comparison, Kummer map, Galois-cohomology comparison,
or vanishing theorem is asserted.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
-- The pinned coinduced-resolution API forms `C(G, X)` in the carrier
-- universe, so the stable universe is `max v w`.
variable (X : TopRep.{max v w} k G)

/-- The homogeneous continuous zero-cochain associated to a coefficient
element with continuous orbit map. -/
def homogeneousZeroCochain (x : X)
    (hx : Continuous (fun g : G => X.ρ g x)) :
    (homogeneousCochains X).X 0 := by
  let f : C(G, X) := ⟨fun g => X.ρ g x, hx⟩
  refine ⟨f, ?_⟩
  rw [mem_invariants]
  intro g
  apply ContinuousMap.ext
  intro h
  change X.ρ g (X.ρ (g⁻¹ * h) x) = X.ρ h x
  change (X.ρ g * X.ρ (g⁻¹ * h)) x = X.ρ h x
  rw [← map_mul]
  simp

/-- The degree-one cocycle obtained as the differential of the homogeneous
zero-cochain associated to `x`. -/
def homogeneousOneCoboundary (x : X)
    (hx : Continuous (fun g : G => X.ρ g x)) :
    cocycles X 1 :=
  (homogeneousCochains X).toCycles 0 1 (homogeneousZeroCochain X x hx)

/-- After inclusion into degree-one cochains, `homogeneousOneCoboundary` is
exactly the differential of `homogeneousZeroCochain`. -/
theorem homogeneousOneCoboundary_iCycles (x : X)
    (hx : Continuous (fun g : G => X.ρ g x)) :
    (homogeneousCochains X).iCycles 1 (homogeneousOneCoboundary X x hx) =
      (homogeneousCochains X).d 0 1 (homogeneousZeroCochain X x hx) := by
  exact ConcreteCategory.congr_hom
    ((homogeneousCochains X).toCycles_i 0 1) (homogeneousZeroCochain X x hx)

/-- Explicit evaluation of the homogeneous degree-one coboundary:
`(g, h) ↦ h • x - g • x`. -/
theorem homogeneousOneCoboundary_apply (x : X)
    (hx : Continuous (fun g : G => X.ρ g x)) (g h : G) :
    ((homogeneousCochains X).iCycles 1
      (homogeneousOneCoboundary X x hx)).1 g h = X.ρ h x - X.ρ g x := by
  rw [homogeneousOneCoboundary_iCycles]
  rw [homogeneousCochains.d_apply]
  simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply]
  rfl

/-- The class map from continuous degree-one cocycles to continuous `H¹`, as
an additive homomorphism. -/
noncomputable abbrev oneCocycleClassHom :
    cocycles X 1 →+ continuousCohomology 1 X :=
  (π X 1).hom.toLinearMap.toAddHom

/-- `oneCocycleClassHom X` sends a continuous degree-one cocycle `z` to its class `π X 1 z`. -/
@[simp]
theorem oneCocycleClassHom_apply (z : cocycles X 1) :
    oneCocycleClassHom X z = π X 1 z :=
  rfl

/-- An explicit homogeneous one-coboundary has zero continuous-cohomology
class. -/
@[simp]
theorem oneCocycleClassHom_homogeneousOneCoboundary (x : X)
    (hx : Continuous (fun g : G => X.ρ g x)) :
    oneCocycleClassHom X (homogeneousOneCoboundary X x hx) = 0 := by
  exact ConcreteCategory.congr_hom
    ((homogeneousCochains X).toCycles_comp_homologyπ 0 1)
    (homogeneousZeroCochain X x hx)

/-- Two continuous one-cocycles which differ by the explicit coboundary of a
coefficient element determine the same class in continuous `H¹`. -/
theorem oneCocycleClassHom_eq_of_sub_eq_homogeneousOneCoboundary
    (z z' : cocycles X 1) (x : X)
    (hx : Continuous (fun g : G => X.ρ g x))
    (h : z - z' = homogeneousOneCoboundary X x hx) :
    oneCocycleClassHom X z = oneCocycleClassHom X z' := by
  rw [← sub_eq_zero, ← map_sub, h,
    oneCocycleClassHom_homogeneousOneCoboundary]

end ContinuousCohomology

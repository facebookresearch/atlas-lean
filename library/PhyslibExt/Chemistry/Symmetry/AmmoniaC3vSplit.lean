/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Symmetry.AmmoniaC3v

/-!
# Axis and standard components of the ammonia internal representation

## i. Overview

The actual ideal-pyramidal NH₃ displacement quotient by translations and rotations
is equivariantly identified with two copies of the generic real permutation
representation on three coordinates. Its mathematical axis/plane splitting and
irreducibility are imported from `MathlibExt.RepresentationTheory.PermutationFinThree`.
Thus the internal representation has two trivial axes A1 and two irreducible
planes E of real dimension two.

## ii. Key results

* `internalAxisStandardEquiv`: the two axis/plane pairs on the actual molecular quotient.
* `internalAxisStandardEquiv_equivariant`: equivariance for the molecular action.

## iii. Table of contents

* A. The internal-mode axis/plane equivalence and its equivariance.

## iv. References

[Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates two A1 modes and two doubly degenerate E pairs. The exact rational
geometry and molecular equivariant quotient construction are derived here.
-/

@[expose] public section

noncomputable section

namespace Chemistry.Symmetry.AmmoniaC3v

open MathlibExt.RepresentationTheory.PermutationFinThree

/-! ## A. The internal-mode axis/plane equivalence and its equivariance -/

/-- The existing ammonia internal-mode quotient is linearly equivalent to two copies
of an axis coordinate and a coordinate-sum-zero Cartesian vector. -/
def internalAxisStandardEquiv (mN mH : ℝ) :
    InternalModeSpace (masses mN mH) positions ≃ₗ[ℝ]
      ((ℝ × StandardSpace) × (ℝ × StandardSpace)) :=
  (internalCartesianEquiv mN mH).trans (axisStandardEquiv.prodCongr axisStandardEquiv)

/-- For all real nitrogen and common hydrogen masses, every coordinate permutation
intertwines the existing internal-mode quotient action with two copies of the product
of a trivial real axis and the coordinate-sum-zero Cartesian subrepresentation.
The molecule has nitrogen at the origin and hydrogens at `e₀,e₁,e₂`; the quotient
removes rigid translations and infinitesimal rotations. The Cartesian action is
`w ↦ w ∘ g.symm` and the nuclear action fixes nitrogen and permutes hydrogen labels.

Source: [Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the two A1 and two E pairs. The exact axis/plane splitting of this
rational model's quotient representation is derived here. -/
theorem internalAxisStandardEquiv_equivariant (mN mH : ℝ) (g : Equiv.Perm (Fin 3))
    (v : InternalModeSpace (masses mN mH) positions) :
    internalAxisStandardEquiv mN mH (internalRepresentation mN mH g v) =
      (((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation).prod
        ((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation)) g
        (internalAxisStandardEquiv mN mH v) := by
  change
    (axisStandardEquiv
        (internalCartesianEquiv mN mH (internalRepresentation mN mH g v)).1,
      axisStandardEquiv
        (internalCartesianEquiv mN mH (internalRepresentation mN mH g v)).2) =
    (((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation) g
        (axisStandardEquiv (internalCartesianEquiv mN mH v).1),
      ((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation) g
        (axisStandardEquiv (internalCartesianEquiv mN mH v).2))
  rw [internalCartesianEquiv_equivariant]
  simp only [cartesianRepresentation, Representation.prod, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.prodMap_apply]
  exact Prod.ext (axisStandardEquiv_equivariant g _) (axisStandardEquiv_equivariant g _)

end Chemistry.Symmetry.AmmoniaC3v

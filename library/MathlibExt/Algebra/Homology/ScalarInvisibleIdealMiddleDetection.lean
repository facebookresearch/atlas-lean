/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarBoundaryQuotientRingTransport
public import MathlibExt.Algebra.Homology.NaturalBoundaryDifferenceCoefficientDetection

/-!
# Scalar restriction retains invisible coefficients and reflects their middle vanishing

The actual ideal comap equality gives an additive map of original
invisible ideals. Faithful scalar restriction and each original
coimage-image probe reflect middle vanishing and coefficient differences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vV

namespace MathlibExt.ScalarBoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar
open MathlibExt.BoundaryObservation

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "CS" => ModuleCat.{vV} S
local notation "P" => M × N

/-- **Actual scalar restriction maps the original invisible ideal additively.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual ideals and \(\Phi_S,\Phi_R\) for their native middle probes.

For \(f\in I_S\), the native scalar end-ring map gives \(H(f)\in I_R\),
by the earned original comap equality. Its addition laws are those of the actual ring map.

Source: derived here.
-/
def scalarInvisibleIdealAddMap (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X →+
      boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X) where
  toFun f := ⟨additiveFunctorEndRingMap (scalarActionRestriction φ) X f.val, by
    change f.val ∈ (boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz)
      ((scalarActionRestriction φ).obj X)).comap
        (additiveFunctorEndRingMap (scalarActionRestriction φ) X)
    rw [scalarInvisibleIdeal_comap]
    exact f.property⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' f g := by apply Subtype.ext; exact map_add _ _ _

/-- **The actual scalar invisible-ideal map retains original coefficient equality.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual ideals and \(\Phi_S,\Phi_R\) for their native middle probes.

Equality of scalar-restricted ideal elements implies equality of their
original End elements, by faithful native scalar restriction.

Source: derived here.
-/
theorem scalarInvisibleIdealAddMap_injective (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    Function.Injective (scalarInvisibleIdealAddMap φ z hz X) := by
  intro f g h
  apply Subtype.ext
  apply additiveFunctorEndRingMap_injective (scalarActionRestriction φ) X
  exact congrArg Subtype.val h

/-- **Actual scalar restriction reflects vanishing of original middle coefficients.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual ideals and \(\Phi_S,\Phi_R\) for their native middle probes.

For original \(f\in I_S\), its native target middle factor vanishes
exactly when its original source middle factor vanishes. Both are the actual
coimage-image factors of the retained original coefficients.

Source: derived here.
-/
theorem scalarInvisibleIdeal_middle_zero_iff (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P)
    (f : boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X) :
    invisibleIdealMiddleProbe (firstLoopActionDefectFamily z hz)
      ((scalarActionRestriction φ).obj X) (scalarInvisibleIdealAddMap φ z hz X f) = 0 ↔
        invisibleIdealMiddleProbe (firstLoopActionDefectFamily z hz) X f = 0 := by
  rw [invisibleIdealMiddleProbe_zero_iff, invisibleIdealMiddleProbe_zero_iff]
  constructor
  · intro h
    apply scalarInvisibleIdealAddMap_injective φ z hz X
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

/-- **Equal original boundary observations remain equal under actual scalar restriction.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual ideals and \(\Phi_S,\Phi_R\) for their native middle probes.

For original \(f,g\) with \(\Omega_S(f)=\Omega_S(g)\), one has
\(\Omega_R(Hf)=\Omega_R(Hg)\), by the original scalar observation square.

Source: derived here.
-/
theorem scalarBoundary_observation_eq (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (f g : End X)
    (h : boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X f =
      boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X g) :
    boundaryEndRepresentation (firstLoopActionDefectFamily z hz) ((scalarActionRestriction φ).obj X)
      (additiveFunctorEndRingMap (scalarActionRestriction φ) X f) =
    boundaryEndRepresentation (firstLoopActionDefectFamily z hz) ((scalarActionRestriction φ).obj X)
      (additiveFunctorEndRingMap (scalarActionRestriction φ) X g) := by
  rw [← scalarBoundary_observation_square, ← scalarBoundary_observation_square, h]

/-- **The actual scalar ideal map retains the original invisible coefficient difference.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
and original product action \(X\) over \(S\). Write \(H=H_\phi\),
\(I_S,I_R\) for the actual ideals and \(\Phi_S,\Phi_R\) for their native middle probes.

For the same original \(f,g\), the native ideal map sends \(f-g\)
to \(H(f)-H(g)\), with the original source and target observation witnesses retained.

Source: derived here.
-/
theorem scalarInvisibleIdeal_difference (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) (f g : End X)
    (h : boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X f =
      boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X g) :
    scalarInvisibleIdealAddMap φ z hz X
      (originalInvisibleDifference (firstLoopActionDefectFamily z hz) X f g h) =
    originalInvisibleDifference (firstLoopActionDefectFamily z hz)
      ((scalarActionRestriction φ).obj X)
      (additiveFunctorEndRingMap (scalarActionRestriction φ) X f)
      (additiveFunctorEndRingMap (scalarActionRestriction φ) X g)
      (scalarBoundary_observation_eq φ z hz X f g h) := by
  apply Subtype.ext
  exact map_sub _ _ _

end MathlibExt.ScalarBoundaryObservation

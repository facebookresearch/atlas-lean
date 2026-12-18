/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalBoundaryIdealCoimageImageProbe
public import MathlibExt.Algebra.Homology.ProductActionCentralDefect

/-!
# The original product action has its actual boundary-observation ring and invisible ideal

The existing first-loop natural defect family instantiates the
original native endomorphism representation. Its ideal and middle
probe retain both monoid actions and arbitrary original ring/module worlds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN vV

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "C" => ModuleCat.{vV} R
local notation "P" => M × N

/-- **The original product action has its actual native boundary-endomorphism representation.**
Fix an arbitrary ring \(R\), monoids \(M,N\), central \(z\in M\),
and an original product action \(X\). The native endomorphisms,
boundary objects and coimage/image factors retain its original module carrier and two actions.

For central \(z\in M\), the given natural selected defect family has
component \(d_X=\rho_X(z,1)-1\). Its original native observation sends
\(f\in\mathrm{End}(X)\) to \((K(f),Q(f))\), retaining both action structures.

Source: derived here.
-/
def productActionBoundaryRing (z : M) (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    End X →+* End (kernel (firstLoopActionDefect z hz X)) ×
      End (cokernel (firstLoopActionDefect z hz X)) :=
  boundaryEndRepresentation (firstLoopActionDefectFamily z hz) X

/-- **The actual invisible ideal retains the original product-action endomorphisms.**
Fix an arbitrary ring \(R\), monoids \(M,N\), central \(z\in M\),
and an original product action \(X\). The native endomorphisms,
boundary objects and coimage/image factors retain its original module carrier and two actions.

For the original \(d_X\), the native kernel ideal consists of actual
endomorphisms invisible on its native kernel and cokernel, with both monoid actions retained.

Source: derived here.
-/
def productActionInvisibleIdeal (z : M) (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    Ideal (End X) := boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X

/-- **The actual invisible product-action ideal is two-sided.**
Fix an arbitrary ring \(R\), monoids \(M,N\), central \(z\in M\),
and an original product action \(X\). The native endomorphisms,
boundary objects and coimage/image factors retain its original module carrier and two actions.

The original endomorphism ring may be noncommutative; its invisible
ideal is two-sided as the kernel of the actual native boundary ring representation.

Source: derived here.
-/
instance productActionInvisibleIdeal_isTwoSided (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    (productActionInvisibleIdeal z hz X).IsTwoSided := inferInstanceAs
  (boundaryInvisibleIdeal (firstLoopActionDefectFamily z hz) X).IsTwoSided

/-- **The invisible product-action ideal has its original actual middle-factor probe.**
Fix an arbitrary ring \(R\), monoids \(M,N\), central \(z\in M\),
and an original product action \(X\). The native endomorphisms,
boundary objects and coimage/image factors retain its original module carrier and two actions.

For original \(f\in I_{d_X}\), the existing additive probe gives
\(\Phi_I(f):\mathrm{coim}\,d_X\to\mathrm{im}\,d_X\) as a native action morphism,
retaining both original monoid actions without scalar-Functor.Linear assumptions.

Source: derived here.
-/
def productActionInvisibleMiddleProbe (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C P) : productActionInvisibleIdeal z hz X →+
      (Abelian.coimage (firstLoopActionDefect z hz X) ⟶
        Abelian.image (firstLoopActionDefect z hz X)) :=
  invisibleIdealMiddleProbe (firstLoopActionDefectFamily z hz) X

/-- **The original product-action middle probe is faithful on the invisible ideal.**
Fix an arbitrary ring \(R\), monoids \(M,N\), central \(z\in M\),
and an original product action \(X\). The native endomorphisms,
boundary objects and coimage/image factors retain its original module carrier and two actions.

If two actual original ideal elements have equal middle factors, their
ambient action endomorphisms agree. The native original inclusion and projection recover them.

Source: derived here.
-/
theorem productActionInvisibleMiddleProbe_injective (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C P) :
    Function.Injective (productActionInvisibleMiddleProbe z hz X) :=
  invisibleIdealMiddleProbe_injective (firstLoopActionDefectFamily z hz) X

end MathlibExt.BoundaryObservation

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatIntegerSquareZeroBoundaryUnitLifting
public import MathlibExt.RingTheory.QuotientUnitSquareZeroIdealAction

/-!
# Original left matrix coefficients act on the nonflat integral two-action module

Original S-linear right-action maps commute with left multiplication.
The actual integral left coefficient is therefore an action endomorphism,
and its native representation preserves the original noncommutative ring order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatLeftMatrixAction

open CategoryTheory CategoryTheory.Limits MathlibExt.SquareZeroBoundary
open MathlibExt.BoundaryObservation MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.NonflatSquareZeroIdeal

local notation "V" => (H.obj X).V

/-- **An original left matrix coefficient is an actual integral action endomorphism.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its two-action module \(X\), and actual integer restriction \(H(X)\).
All integral scalars, right actions and left coefficient values retain their native meaning.

For \(t\in S\), the actual coefficient sends \(x\mapsto tx\) on \(H(X)\).
Original S-linear right-action maps commute with it by their native scalar law,
so both original monoid actions are retained even when \(t\) is noncentral.

Source: derived here.
-/
def leftMatrixEnd (t : S) : End (H.obj X) := End.of
  { hom := ModuleCat.ofHom
      { toFun := fun x => t * x
        map_add' := fun x y => mul_add t x y
        map_smul' := by
          intro r x
          change t * ((r : S) * x) = (r : S) * (t * x)
          rw [← mul_assoc, (Int.cast_commute r t).eq.symm, mul_assoc] }
    comm p := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change t * ((H.obj X).ρ p).asHom x = ((H.obj X).ρ p).asHom (t * x)
      rw [scalarActionRestriction_action_value φ X p x,
        scalarActionRestriction_action_value φ X p (t * x)]
      change t • (X.ρ p).asHom x = (X.ρ p).asHom (t • x)
      exact ((X.ρ p).asHom.hom.map_smul t x).symm }

/-- **The actual integral left coefficient retains its original matrix value.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its two-action module \(X\), and actual integer restriction \(H(X)\).
All integral scalars, right actions and left coefficient values retain their native meaning.

For original \(t,x\in S\), the native action endomorphism value is
exactly \(tx\), on the original nonflat integral carrier.

Source: derived here.
-/
theorem leftMatrixEnd_value (t : S) (x : V) : (leftMatrixEnd t).asHom.hom x = t * x := rfl

/-- **Original left matrix coefficients form an actual ring representation.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its two-action module \(X\), and actual integer restriction \(H(X)\).
All integral scalars, right actions and left coefficient values retain their native meaning.

The native map \(t\mapsto L_t\) preserves the original product
\(L_{ts}=L_tL_s\), with End multiplication represented by function composition.
Addition and unit are the original matrix coefficient operations.

Source: derived here.
-/
def leftMatrixRepresentation : S →+* End (H.obj X) where
  toFun := leftMatrixEnd
  map_one' := by
    apply (End.homEquiv).injective
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact one_mul x
  map_mul' t s := by
    apply (End.homEquiv).injective
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_assoc t s x
  map_zero' := by
    apply (End.homEquiv).injective
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact zero_mul x
  map_add' t s := by
    apply (End.homEquiv).injective
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact add_mul t s x

/-- **The original swap matrix is an actual unit coefficient.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its two-action module \(X\), and actual integer restriction \(H(X)\).
All integral scalars, right actions and left coefficient values retain their native meaning.

Let \(s=E_{12}+E_{21}\in S\). The actual matrix equation \(s^2=1\)
gives its original native unit with inverse itself.

Source: derived here.
-/
def swapMatrixUnit : Sˣ :=
  ⟨Matrix.stdBasisMatrix 0 1 1 + Matrix.stdBasisMatrix 1 0 1,
    Matrix.stdBasisMatrix 0 1 1 + Matrix.stdBasisMatrix 1 0 1,
    by decide, by decide⟩

/-- **The original swap unit has its actual integral action representation.**
Use the original noncommutative matrix ring \(S=M_2(\mathbb Z/4)\),
its two-action module \(X\), and actual integer restriction \(H(X)\).
All integral scalars, right actions and left coefficient values retain their native meaning.

The native unit-map of the actual left matrix representation gives
\(u=L_s\) on the original nonflat integral product-action module.

Source: derived here.
-/
def swapActionUnit : (End (H.obj X))ˣ :=
  Units.map leftMatrixRepresentation.toMonoidHom swapMatrixUnit

end MathlibExtTest.NonflatLeftMatrixAction

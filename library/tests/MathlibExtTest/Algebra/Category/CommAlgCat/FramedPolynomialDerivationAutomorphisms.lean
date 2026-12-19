/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Equivalence
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Naturality
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integral polynomial framed automorphisms

The native polynomial derivation with value one on `X` acts on the canonical
split extension of `ℤ[X]` by itself as `(p,m) ↦ (p,m+p′)`. Its action on
`(X,0)` is nonidentity, composition gives two shifts, and its actual inverse
subtracts the derivative.

Coefficient pushout by multiplication by two doubles the derivative on the
actual canonical quotient image. Base pullback along `X ↦ 0` kills this
automorphism while retaining the new base coordinate. The coefficient module
in that pullback is nonflat: the nonzero scalar `X` annihilates its element one.
-/

@[expose] public noncomputable section

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension
open scoped ModuleCat.Algebra

namespace MathlibExtTest.FramedPolynomialDerivationAutomorphisms

abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (Polynomial ℤ)
abbrev M : ModuleCat ↥S := ModuleCat.of ↥S (Polynomial ℤ)
abbrev e : FramedSquareZeroExtension S M := split S M

/-- Use the actual coefficient action restricted through the bundled residue algebra. -/
local instance coefficientIntModule : Module ℤ M.carrier := by
  letI : Module ↥S M.carrier := M.isModule
  exact Module.compHom M.carrier (algebraMap ℤ ↥S)

/-- The canonical coefficient action has its native residue-algebra scalar tower. -/
local instance coefficientIntTower :
    @IsScalarTower ℤ ↥S M.carrier S.algebra.toSMul M.isModule.toSMul
      coefficientIntModule.toSMul :=
  ModuleCat.Algebra.instIsScalarTowerCarrier (S₀ := ℤ) (S := ↥S) (M := M)

/-- Mathlib's polynomial derivation, with value one on the indeterminate. -/
def derivative : Derivation ℤ ↥S M.carrier :=
  Polynomial.mkDerivation ℤ (1 : M.carrier)

/-- Its value is the ordinary formal derivative, with all integral coefficients retained. -/
@[simp]
theorem derivative_apply (p : Polynomial ℤ) : derivative p = p.derivative := by
  change Polynomial.mkDerivation ℤ (1 : M.carrier) p = p.derivative
  rw [Polynomial.mkDerivation_apply]
  change p.derivative * (1 : Polynomial ℤ) = p.derivative
  exact mul_one _

private theorem split_ofDerivation_apply (d : Derivation ℤ ↥S M.carrier)
    (p m : Polynomial ℤ) :
    (Hom.ofDerivation e d).hom.hom ((p, m) : ↥e.E) =
      ((p, m + d p) : ↥e.E) := by
  refine (Hom.ofDerivation_apply e d ((p, m) : ↥e.E)).trans ?_
  let x : TrivSqZeroExt (Polynomial ℤ) (Polynomial ℤ) := (p, m)
  change x + (TrivSqZeroExt.inr (d p) : TrivSqZeroExt (Polynomial ℤ) (Polynomial ℤ)) =
    ((p, m + d p) : TrivSqZeroExt (Polynomial ℤ) (Polynomial ℤ))
  exact TrivSqZeroExt.ext (add_zero p) rfl

/-- The framed polynomial shift furnished by the general derivation construction. -/
def shift : e ⟶ e := Hom.ofDerivation e derivative

/-- The same map as an actual categorical automorphism of the framed extension. -/
def shiftAut : CategoryTheory.Aut e :=
  CommAlgCat.FramedSquareZeroExtension.Aut.ofDerivation e derivative

/-- The polynomial shift fixes the polynomial coordinate and adds its derivative to the kernel. -/
@[simp]
theorem shift_apply (p m : Polynomial ℤ) :
    shift.hom.hom ((p, m) : ↥e.E) = ((p, m + p.derivative) : ↥e.E) := by
  change (Hom.ofDerivation e derivative).hom.hom ((p, m) : ↥e.E) = _
  exact (split_ofDerivation_apply derivative p m).trans
    (congrArg (fun z : M.carrier => ((p, m + z) : ↥e.E)) (derivative_apply p))

/-- The indeterminate is moved by the nonzero framed kernel element one. -/
theorem shift_variable :
    shift.hom.hom ((Polynomial.X, 0) : ↥e.E) = ((Polynomial.X, 1) : ↥e.E) := by
  simpa only [Polynomial.derivative_X, zero_add] using shift_apply Polynomial.X 0

/-- The shift is a nonidentity morphism of the actual framed extension. -/
theorem shift_ne_identity : shift ≠ 𝟙 e := by
  intro h
  have hv := congrArg
    (fun f : e ⟶ e => (f.hom.hom ((Polynomial.X, 0) : ↥e.E)).snd) h
  change (shift.hom.hom ((Polynomial.X, 0) : ↥e.E)).snd = 0 at hv
  rw [shift_variable] at hv
  exact one_ne_zero hv

/-- The reverse framed-map equivalence recovers the ordinary polynomial derivative. -/
theorem shift_recovered_derivation (p : Polynomial ℤ) :
    (Hom.derivationEquiv e shift) p = p.derivative := by
  change (Hom.ofDerivation e derivative).toDerivation p = p.derivative
  rw [Hom.toDerivation_ofDerivation, derivative_apply]

/-- Two actual shifts correspond to the sum of the native derivations. -/
theorem two_shifts_derivation : shift ≫ shift =
    Hom.ofDerivation e (derivative + derivative) :=
  (Hom.ofDerivation_comp e derivative derivative).symm

/-- Composition doubles the derivative without changing the polynomial coordinate. -/
@[simp]
theorem two_shifts_apply (p m : Polynomial ℤ) :
    (shift ≫ shift).hom.hom ((p, m) : ↥e.E) =
      ((p, m + 2 * p.derivative) : ↥e.E) := by
  change shift.hom.hom (shift.hom.hom ((p, m) : ↥e.E)) = _
  rw [shift_apply, shift_apply]
  apply TrivSqZeroExt.ext
  · rfl
  · change m + p.derivative + p.derivative = m + 2 * p.derivative
    rw [two_mul, add_assoc]

/-- Two shifts carry `(X,0)` to `(X,2)` in the integral split extension. -/
theorem two_shifts_variable :
    (shift ≫ shift).hom.hom ((Polynomial.X, 0) : ↥e.E) =
      ((Polynomial.X, 2) : ↥e.E) := by
  simpa only [Polynomial.derivative_X, mul_one, zero_add] using
    two_shifts_apply Polynomial.X 0

/-- Native automorphism multiplication has the same nonzero double shift. -/
theorem squared_automorphism_variable :
    (shiftAut * shiftAut).asIso.hom.hom.hom ((Polynomial.X, 0) : ↥e.E) =
      ((Polynomial.X, 2) : ↥e.E) := by
  change (shift ≫ shift).hom.hom ((Polynomial.X, 0) : ↥e.E) = _
  exact two_shifts_variable

/-- The actual inverse automorphism is obtained from the negative native derivation. -/
theorem inverse_derivation : shiftAut.asIso.inv = Hom.ofDerivation e (-derivative) :=
  CommAlgCat.FramedSquareZeroExtension.Aut.ofDerivation_inv e derivative

/-- The inverse subtracts the derivative from every kernel coordinate. -/
@[simp]
theorem inverse_apply (p m : Polynomial ℤ) :
    shiftAut.asIso.inv.hom.hom ((p, m) : ↥e.E) =
      ((p, m - p.derivative) : ↥e.E) := by
  rw [inverse_derivation, split_ofDerivation_apply]
  change ((p, m + -(derivative p)) : ↥e.E) = (p, m - p.derivative)
  rw [derivative_apply, sub_eq_add_neg]

/-- The inverse shift moves `(X,0)` to `(X,-1)`. -/
theorem inverse_variable :
    (shiftAut⁻¹).asIso.hom.hom.hom ((Polynomial.X, 0) : ↥e.E) =
      ((Polynomial.X, -1) : ↥e.E) := by
  change shiftAut.asIso.inv.hom.hom ((Polynomial.X, 0) : ↥e.E) = _
  simpa only [Polynomial.derivative_X, zero_sub] using inverse_apply Polynomial.X 0

/-- A noninvertible, nonzero coefficient map on the integral polynomial module. -/
def doubleCoefficient : M.carrier →ₗ[↥S] M.carrier :=
  (2 : ↥S) • LinearMap.id

@[simp]
theorem doubleCoefficient_apply (p : Polynomial ℤ) :
    doubleCoefficient p = 2 * p := rfl

/-- Multiplication by two misses one, so this coefficient transport is not an equivalence. -/
theorem doubleCoefficient_not_surjective : ¬ Function.Surjective doubleCoefficient := by
  intro h
  obtain ⟨p, hp⟩ := h 1
  have hpMul : (2 : Polynomial ℤ) * p = 1 :=
    (doubleCoefficient_apply p).symm.trans hp
  have hv : (2 : ℤ) * p.eval 0 = 1 := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one] using
      congrArg (Polynomial.eval (0 : ℤ)) hpMul
  exact (by decide : ¬ (2 : ℤ) ∣ 1) ⟨p.eval 0, hv.symm⟩

/-- The coefficient transport is Mathlib's native composition of a linear map and derivation. -/
@[simp]
theorem coefficient_derivative_apply (p : Polynomial ℤ) :
    (doubleCoefficient.compDer derivative) p = 2 * p.derivative := by
  change doubleCoefficient (derivative p) = 2 * p.derivative
  rw [derivative_apply, doubleCoefficient_apply]

abbrev coefficientExtension := e.pushout doubleCoefficient

/-- The native automorphism map of the actual universal coefficient pushout. -/
def coefficientAut : CategoryTheory.Aut coefficientExtension :=
  (pushoutFunctor doubleCoefficient).mapAut e shiftAut

abbrev coefficientShift : coefficientExtension ⟶ coefficientExtension :=
  coefficientAut.asIso.hom

/-- The actual canonical algebra image of the original polynomial lift. -/
def coefficientVariable : ↥coefficientExtension.E :=
  (e.pushoutRelativeHom doubleCoefficient).hom.hom ((Polynomial.X, 0) : ↥e.E)

/-- The general naturality law identifies the actual coefficient-pushed map. -/
theorem coefficient_shift_derivation : coefficientShift =
    Hom.ofDerivation coefficientExtension (doubleCoefficient.compDer derivative) := by
  exact congrArg (fun a : CategoryTheory.Aut coefficientExtension => a.asIso.hom)
    (CommAlgCat.FramedSquareZeroExtension.Aut.pushout_ofDerivation
      e doubleCoefficient derivative)

/-- The canonical quotient image of `(X,0)` moves by the coefficient with frame two. -/
theorem coefficient_variable_shift : coefficientShift.hom.hom coefficientVariable =
    coefficientVariable + coefficientExtension.framingInclusion (2 : M.carrier) := by
  have hp : coefficientExtension.proj.hom coefficientVariable = Polynomial.X :=
    (e.pushoutRelativeHom doubleCoefficient).map_proj ((Polynomial.X, 0) : ↥e.E)
  rw [coefficient_shift_derivation, Hom.ofDerivation_apply, hp,
    coefficient_derivative_apply, Polynomial.derivative_X, mul_one]

/-- Doubling coefficients retains a nonidentity shift on the actual quotient algebra. -/
theorem coefficient_shift_ne_identity : coefficientShift ≠ 𝟙 coefficientExtension := by
  intro h
  have hv := congrArg
    (fun f : coefficientExtension ⟶ coefficientExtension => f.hom.hom coefficientVariable) h
  change coefficientShift.hom.hom coefficientVariable = coefficientVariable at hv
  rw [coefficient_variable_shift] at hv
  have hi : coefficientExtension.framingInclusion (2 : M.carrier) = 0 :=
    add_left_cancel (hv.trans (add_zero coefficientVariable).symm)
  have htwo : (2 : M.carrier) = 0 := coefficientExtension.framingInclusion_injective
    (hi.trans (map_zero coefficientExtension.framingInclusion).symm)
  have hc : (2 : ℤ) = 0 := by
    simpa only [Polynomial.coeff_ofNat_zero, Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial ℤ => p.coeff 0) htwo
  exact (by decide : (2 : ℤ) ≠ 0) hc

/-- Evaluation at zero is an actual integral algebra endomap of the base. -/
def zeroBase : S ⟶ S :=
  CommAlgCat.ofHom (Polynomial.aeval (0 : Polynomial ℤ))

abbrev zeroBaseCoefficient : ModuleCat ↥S :=
  (ModuleCat.restrictScalars zeroBase.hom.toRingHom).obj M
abbrev zeroBaseExtension := e.basePullback zeroBase

/-- The native coefficient comparison supplies actual polynomial one in the restricted module. -/
local instance zeroBaseCoefficientOne : OfNat zeroBaseCoefficient.carrier 1 where
  ofNat := basePullbackCoefficientKLinear (M := M) zeroBase (1 : M.carrier)

/-- In the native restricted coefficient module, the new indeterminate kills one. -/
theorem zeroBase_coefficient_X :
    (Polynomial.X : ↥S) • (1 : zeroBaseCoefficient.carrier) = 0 := by
  change Polynomial.aeval (0 : Polynomial ℤ) Polynomial.X * (1 : Polynomial ℤ) = 0
  simp

/-- This base change is nonflat, as detected by its actual restricted coefficient action. -/
theorem zeroBase_coefficient_not_flat :
    ¬ Module.Flat ↥S zeroBaseCoefficient.carrier := by
  intro h
  let : Module.Flat ↥S zeroBaseCoefficient.carrier := h
  have hr : IsRegular (Polynomial.X : ↥S) := IsRegular.of_ne_zero Polynomial.X_ne_zero
  have hzero : (1 : zeroBaseCoefficient.carrier) = 0 :=
    hr.smul_eq_zero_iff_right.mp zeroBase_coefficient_X
  have hzeroPoly : (1 : Polynomial ℤ) = 0 := by
    let c := ModuleCat.restrictScalarsComp'App (algebraMap ℤ ↥S) zeroBase.hom.toRingHom
      (algebraMap ℤ ↥S) (by
        apply RingHom.ext
        intro a
        exact (zeroBase.hom.commutes a).symm) M
    have hi : Function.Injective (basePullbackCoefficientKLinear (M := M) zeroBase) :=
      c.toLinearEquiv.injective
    change (1 : M.carrier) = 0
    apply hi
    change basePullbackCoefficientKLinear (M := M) zeroBase (1 : M.carrier) = 0 at hzero
    exact hzero.trans (map_zero (basePullbackCoefficientKLinear (M := M) zeroBase)).symm
  exact one_ne_zero hzeroPoly

/-- The native derivation transport vanishes along evaluation at zero. -/
theorem zeroBase_derivation : basePullbackDerivation zeroBase derivative = 0 := by
  let : Module ↥S zeroBaseCoefficient.carrier := zeroBaseCoefficient.isModule
  let : Module ℤ zeroBaseCoefficient.carrier :=
    Module.compHom zeroBaseCoefficient.carrier (algebraMap ℤ ↥S)
  refine Derivation.ext fun p => ?_
  rw [basePullbackDerivation_apply]
  change derivative (Polynomial.aeval (0 : Polynomial ℤ) p) = 0
  rw [derivative.map_aeval, map_zero, smul_zero]

/-- The native automorphism map of the actual compatible-pair pullback. -/
def zeroBaseAut : CategoryTheory.Aut zeroBaseExtension :=
  (basePullbackFunctor zeroBase).mapAut e shiftAut

abbrev zeroBaseShift : zeroBaseExtension ⟶ zeroBaseExtension := zeroBaseAut.asIso.hom

/-- Evaluation at zero kills the entire actual pulled-back polynomial automorphism. -/
theorem zeroBase_automorphism_identity : zeroBaseAut = 1 := by
  change (basePullbackFunctor zeroBase).mapAut e
    (CommAlgCat.FramedSquareZeroExtension.Aut.ofDerivation e derivative) = _
  rw [CommAlgCat.FramedSquareZeroExtension.Aut.basePullback_ofDerivation,
    zeroBase_derivation, CommAlgCat.FramedSquareZeroExtension.Aut.ofDerivation_zero]

/-- A compatible pair whose new base coordinate is `X`, although its old lift is zero. -/
def zeroBaseVariable : ↥zeroBaseExtension.E :=
  e.basePullbackMk zeroBase ((0, 0) : ↥e.E) Polynomial.X (by
    change (0 : Polynomial ℤ) = Polynomial.aeval (0 : Polynomial ℤ) Polynomial.X
    simp)

/-- The actual pullback map retains this nonzero new-base coordinate while fixing its lift. -/
theorem zeroBase_variable_shift :
    (zeroBaseShift.hom.hom zeroBaseVariable).val =
      (((0, 0) : ↥e.E), Polynomial.X) := by
  change (zeroBaseAut.asIso.hom.hom.hom zeroBaseVariable).val = _
  rw [zeroBase_automorphism_identity]
  rfl

end MathlibExtTest.FramedPolynomialDerivationAutomorphisms

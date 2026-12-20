/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.CoefficientDiagonal
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutBaer
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Additivity in the coefficient map of a square-zero extension

The two canonical maps from E to its pushouts along φ and ψ have the same base projection.
Their paired map into the binary Baer fibre descends to its actual antidiagonal quotient.
The target kernel framing adds the two canonical kernel coordinates, so this is a relative
map over φ+ψ. The coefficient-pushout universal property gives a fixed-framing comparison
from the (φ+ψ)-pushout to that Baer representative.

Descending this actual comparison proves additivity of coefficient pushout on extension
classes. For a fixed class, the coefficient action is an additive homomorphism. Equivalently,
the map from coefficient linear maps to the existing additive maps on extension classes is
additive. All coefficient modules are arbitrary; no scalar action on extension classes,
flatness, or S-algebra structure on E is assumed here.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The actual diagonal relative map factors through the sum-coefficient pushout. -/
def coefficientAdditivityHom (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    Hom (e.pushout (φ + ψ)) ((e.pushout φ).baerSumRep (e.pushout ψ)) :=
  e.pushoutDesc (φ + ψ) (e.coefficientDiagonal φ ψ)

/-- The comparison restricts to the actual paired quotient map on the original algebra. -/
@[reassoc]
theorem coefficientAdditivityHom_comp_hom (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushoutRelativeHom (φ + ψ)).hom ≫ (e.coefficientAdditivityHom φ ψ).hom =
      (e.coefficientDiagonal φ ψ).hom :=
  e.pushoutDesc_comp_hom (φ + ψ) (e.coefficientDiagonal φ ψ)

/-- Its relative restriction is the constructed diagonal, including its coefficient index. -/
theorem coefficientAdditivityHom_comp (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushoutRelativeHom (φ + ψ)).comp
        (RelativeHom.ofHom (e.coefficientAdditivityHom φ ψ)) = e.coefficientDiagonal φ ψ :=
  e.pushoutDesc_comp (φ + ψ) (e.coefficientDiagonal φ ψ)

/-- On the original algebra, the factor has the same value as the actual diagonal quotient. -/
theorem coefficientAdditivityHom_inl (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (a : ↥e.E) :
    (e.coefficientAdditivityHom φ ψ).hom ((e.pushoutRelativeHom (φ + ψ)).hom a) =
      (e.coefficientDiagonal φ ψ).hom a := by
  have h := congrArg
    (fun f : e.E ⟶ ((e.pushout φ).baerSumRep (e.pushout ψ)).E => f.hom a)
    (e.coefficientAdditivityHom_comp_hom φ ψ)
  exact h

/-- The fixed-framing factor acts as identity on the constructed N-kernel coordinates. -/
theorem coefficientAdditivityHom_kernel_frame (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushout (φ + ψ)).ker) :
    ((e.pushout φ).baerSumRep (e.pushout ψ)).kerIso
        ((RelativeHom.ofHom (e.coefficientAdditivityHom φ ψ)).kernelMap x) =
      (e.pushout (φ + ψ)).kerIso x :=
  (RelativeHom.ofHom (e.coefficientAdditivityHom φ ψ)).kernelMap_frame x

/-- On an original kernel element the factor has the actual sum of its two target coordinates. -/
theorem coefficientAdditivityHom_original_frame (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (x : ↥e.ker) :
    ((e.pushout φ).baerSumRep (e.pushout ψ)).kerIso
        (((e.pushoutRelativeHom (φ + ψ)).comp
          (RelativeHom.ofHom (e.coefficientAdditivityHom φ ψ))).kernelMap x) =
      φ (e.kerIso x) + ψ (e.kerIso x) := by
  rw [coefficientAdditivityHom_comp]
  exact e.coefficientDiagonal_kernelMap_frame φ ψ x

/-- The actual fixed-framing comparison identifies the sum-coefficient pushout with Baer sum. -/
theorem pushout_addCoefficient_equiv (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    (e.pushout (φ + ψ)).Equiv ((e.pushout φ).baerSumRep (e.pushout ψ)) :=
  (e.coefficientAdditivityHom φ ψ).equiv

end CommAlgCat.FramedSquareZeroExtension

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P Q : ModuleCat.{u} ↥S}

/-- Coefficient pushout is additive in the coefficient linear map for every fixed class. -/
@[simp]
theorem exalcommPushout_addCoefficient (φ ψ : M.carrier →ₗ[↥S] N.carrier)
    (c : Exalcomm S M) :
    exalcommPushout (φ + ψ) c = exalcommPushout φ c + exalcommPushout ψ c := by
  refine _root_.Quotient.inductionOn c ?_
  intro e
  exact _root_.Quotient.sound (e.pushout_addCoefficient_equiv φ ψ)

/-- Evaluation on a fixed extension class is an actual additive coefficient homomorphism. -/
def exalcommCoefficientHom (c : Exalcomm S M) :
    (M.carrier →ₗ[↥S] N.carrier) →+ Exalcomm S N where
  toFun φ := exalcommPushout φ c
  map_zero' := exalcommPushout_zeroCoefficient c
  map_add' φ ψ := exalcommPushout_addCoefficient φ ψ c

@[simp]
theorem exalcommCoefficientHom_apply (c : Exalcomm S M) (φ : M.carrier →ₗ[↥S] N.carrier) :
    exalcommCoefficientHom c φ = exalcommPushout φ c := rfl

/-- Additivity also holds as an equality of the existing additive maps on extension classes. -/
theorem exalcommPushoutHom_addCoefficient (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    exalcommPushoutHom (φ + ψ) = exalcommPushoutHom φ + exalcommPushoutHom ψ := by
  ext c
  exact exalcommPushout_addCoefficient φ ψ c

/-- The zero coefficient map is zero in the existing additive-homomorphism space. -/
@[simp]
theorem exalcommPushoutHom_zeroCoefficient :
    exalcommPushoutHom (0 : M.carrier →ₗ[↥S] N.carrier) = 0 := by
  ext c
  exact exalcommPushout_zeroCoefficient c

/-- Coefficient pushout is additive with values in the existing additive-homomorphism space. -/
def exalcommPushoutHomCoefficients :
    (M.carrier →ₗ[↥S] N.carrier) →+ (Exalcomm S M →+ Exalcomm S N) where
  toFun := exalcommPushoutHom
  map_zero' := exalcommPushoutHom_zeroCoefficient
  map_add' := exalcommPushoutHom_addCoefficient

@[simp]
theorem exalcommPushoutHomCoefficients_apply (φ : M.carrier →ₗ[↥S] N.carrier) :
    exalcommPushoutHomCoefficients φ = exalcommPushoutHom φ := rfl

/-- Negating an arbitrary coefficient linear map negates its value on each extension class. -/
@[simp]
theorem exalcommPushout_negLinearMap (φ : M.carrier →ₗ[↥S] N.carrier) (c : Exalcomm S M) :
    exalcommPushout (-φ) c = -(exalcommPushout φ c) :=
  map_neg (exalcommCoefficientHom c) φ

/-- Subtraction of coefficient maps acts by subtraction on each extension class. -/
theorem exalcommPushout_subCoefficient (φ ψ : M.carrier →ₗ[↥S] N.carrier) (c : Exalcomm S M) :
    exalcommPushout (φ - ψ) c = exalcommPushout φ c - exalcommPushout ψ c :=
  map_sub (exalcommCoefficientHom c) φ ψ

/-- Every finite sum of coefficient maps acts by the corresponding finite Baer sum. -/
theorem exalcommPushout_sumCoefficients {ι : Type*} (t : Finset ι)
    (f : ι → M.carrier →ₗ[↥S] N.carrier) (c : Exalcomm S M) :
    exalcommPushout (∑ i ∈ t, f i) c = ∑ i ∈ t, exalcommPushout (f i) c :=
  map_sum (exalcommCoefficientHom c) f t

/-- Negation of coefficients also negates the actual additive map on extension classes. -/
theorem exalcommPushoutHom_negLinearMap (φ : M.carrier →ₗ[↥S] N.carrier) :
    exalcommPushoutHom (-φ) = -exalcommPushoutHom φ := by
  ext c
  exact exalcommPushout_negLinearMap φ c

/-- Coefficient additivity commutes with a further actual coefficient pushout. -/
theorem exalcommPushout_addCoefficient_postcomp (φ ψ : M.carrier →ₗ[↥S] N.carrier)
    (θ : N.carrier →ₗ[↥S] P.carrier) (c : Exalcomm S M) :
    exalcommPushout θ (exalcommPushout (φ + ψ) c) =
      exalcommPushout (θ.comp φ) c + exalcommPushout (θ.comp ψ) c := by
  rw [exalcommPushout_addCoefficient, exalcommPushout_add,
    exalcommPushout_comp, exalcommPushout_comp]

/-- Coefficient additivity commutes with an actual prior coefficient pushout. -/
theorem exalcommPushout_addCoefficient_precomp (χ : Q.carrier →ₗ[↥S] M.carrier)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (c : Exalcomm S Q) :
    exalcommPushout (φ + ψ) (exalcommPushout χ c) =
      exalcommPushout (φ.comp χ) c + exalcommPushout (ψ.comp χ) c := by
  rw [exalcommPushout_addCoefficient, exalcommPushout_comp, exalcommPushout_comp]

/-- Coefficient pushout of a finite double sum of coefficient maps is the corresponding finite double Baer sum of their pushouts. -/
theorem exalcommPushout_doubleSumCoefficients {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → M.carrier →ₗ[↥S] N.carrier) (c : Exalcomm S M) :
    exalcommPushout (∑ i ∈ s, ∑ j ∈ t, f i j) c =
      ∑ i ∈ s, ∑ j ∈ t, exalcommPushout (f i j) c := by
  rw [exalcommPushout_sumCoefficients]
  simp_rw [exalcommPushout_sumCoefficients]

end CommAlgCat

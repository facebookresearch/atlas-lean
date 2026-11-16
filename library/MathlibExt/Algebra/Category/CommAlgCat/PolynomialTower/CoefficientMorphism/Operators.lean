/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Kaehler.CoefficientRingSquare

/-!
# Coefficient maps for morphisms of algebra towers

A morphism between two-step algebra towers with a common coefficient ring
gives ring squares for base, total, and relative differentials. Applying the
coefficient differential map to each square gives the three corresponding
linear maps.
-/

@[expose] public section

noncomputable section

universe uk uP uQ uP' uQ' uA

namespace CommAlgCat.PolynomialTower.CoefficientSplit

variable {k : Type uk} {P : Type uP} {Q : Type uQ}
  {P' : Type uP'} {Q' : Type uQ'} {A : Type uA}
  [CommRing k] [CommRing P] [CommRing Q] [CommRing P'] [CommRing Q'] [CommRing A]
  [Algebra k P] [Algebra P Q] [Algebra k Q] [IsScalarTower k P Q]
  [Algebra k P'] [Algebra P' Q'] [Algebra k Q'] [IsScalarTower k P' Q']
  [Algebra P A] [Algebra Q A] [IsScalarTower P Q A]
  [Algebra P' A] [Algebra Q' A] [IsScalarTower P' Q' A]

/-- A morphism of two-step algebra towers with their augmentations to a common coefficient ring. -/
structure Morphism where
  base : P →ₐ[k] P'
  total : Q →ₐ[k] Q'
  inclusion_commutes :
    total.toRingHom.comp (algebraMap P Q) = (algebraMap P' Q').comp base.toRingHom
  base_augmentation : algebraMap P A = (algebraMap P' A).comp base.toRingHom
  total_augmentation : algebraMap Q A = (algebraMap Q' A).comp total.toRingHom

namespace Morphism

variable (f : Morphism (k := k) (P := P) (Q := Q) (P' := P') (Q' := Q') (A := A))

/-- The coefficient ring square of the base algebra map. -/
def baseSquare : KaehlerDifferential.CoefficientRingSquare k k P P' A A where
  ground := RingHom.id k
  algebra := f.base.toRingHom
  coefficient := RingHom.id A
  ground_commutes := by ext r; exact f.base.commutes r
  augmentation_commutes := f.base_augmentation

/-- The coefficient ring square of the total algebra map. -/
def absoluteSquare : KaehlerDifferential.CoefficientRingSquare k k Q Q' A A where
  ground := RingHom.id k
  algebra := f.total.toRingHom
  coefficient := RingHom.id A
  ground_commutes := by ext r; exact f.total.commutes r
  augmentation_commutes := f.total_augmentation

/-- The coefficient ring square over the induced base algebra map. -/
def relativeSquare : KaehlerDifferential.CoefficientRingSquare P P' Q Q' A A where
  ground := f.base.toRingHom
  algebra := f.total.toRingHom
  coefficient := RingHom.id A
  ground_commutes := f.inclusion_commutes
  augmentation_commutes := f.total_augmentation

/-- The induced map on the base differentials with coefficients. -/
def baseOperator :
    KaehlerDifferential.Coefficient k P A →ₗ[A] KaehlerDifferential.Coefficient k P' A :=
  KaehlerDifferential.coefficientMapOfRingSquare f.baseSquare

/-- The induced map on the total differentials over the original ground ring. -/
def absoluteOperator :
    KaehlerDifferential.Coefficient k Q A →ₗ[A] KaehlerDifferential.Coefficient k Q' A :=
  KaehlerDifferential.coefficientMapOfRingSquare f.absoluteSquare

/-- The induced map on the relative differentials over the changing base. -/
def relativeOperator :
    KaehlerDifferential.Coefficient P Q A →ₗ[A] KaehlerDifferential.Coefficient P' Q' A :=
  KaehlerDifferential.coefficientMapOfRingSquare f.relativeSquare

end Morphism

end CommAlgCat.PolynomialTower.CoefficientSplit

end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainFiltration
public import MathlibExt.RepresentationTheory.CochainCupCoefficientNaturality

/-!
# Multiplication of ideal-power filtered cochains

The coefficient product `I^a ⊗ I^b → I^(a+b)` contracts the existing cup pairing
to a signed pairing of the coefficient cochain complexes. Reducing both
input coefficients modulo their next powers agrees with reducing the output
modulo its next power. The pairings keep the cochain cup formula and its Leibniz
sign `(-1)^p`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory MonoidalCategory
open Representation.StableIdealPowerProducts
open scoped TensorProduct

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- Multiplication of ideal powers as a representation morphism. -/
def powerMultiplication (a b : ℕ) :
    powerCoefficient k α I hI a ⊗ powerCoefficient k α I hI b ⟶
      powerCoefficient k α I hI (a + b) :=
  Rep.ofHom
    { toLinearMap := powerProduct k I a b
      isIntertwining' g := by
        apply TensorProduct.ext
        intro x y
        simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
        apply Subtype.ext
        simp only [powerProduct_tmul_val]
        change α g (x : R) * α g (y : R) = α g ((x : R) * (y : R))
        exact ((α g).map_mul (x : R) (y : R)).symm }

/-- The cup pairing contracted by the coefficient multiplication of ideal powers. -/
def powerPairing (a b : ℕ) : HomologicalComplex.CochainGradedPairing
    (powerCochains k G α I hI a) (powerCochains k G α I hI b)
    (powerCochains k G α I hI (a + b)) :=
  (inhomogeneousCupPairing G k (powerCoefficient k α I hI a)
    (powerCoefficient k α I hI b)).whisker (𝟙 _) (𝟙 _)
      ((cochainsFunctor k G).map (powerMultiplication k G α I hI a b))

/-- The component of the contracted pairing is the cup component followed by
 coefficient multiplication on cochains. -/
@[simp] theorem powerPairing_pair (a b p q : ℕ) :
    (powerPairing k G α I hI a b).pair p q =
      (inhomogeneousCupPairing G k (powerCoefficient k α I hI a)
        (powerCoefficient k α I hI b)).pair p q ≫
      ((cochainsFunctor k G).map (powerMultiplication k G α I hI a b)).f (p + q) := by
  simp [powerPairing, HomologicalComplex.CochainGradedPairing.whisker_pair]

/-- The contracted cup value is the product of the front coefficient and the prefix action
 on the back coefficient, in the cochain order. -/
theorem powerPairing_apply (a b p q : ℕ)
    (x : (powerCochains k G α I hI a).X p)
    (y : (powerCochains k G α I hI b).X q) (g : Fin (p + q) → G) :
    ((((powerPairing k G α I hI a b).pair p q).hom (x ⊗ₜ[k] y)) g : R) =
      (x (fun i => g (Fin.castAdd q i)) : R) *
        α (Fin.partialProd g (Fin.natAdd p (0 : Fin (q + 1))))
          (y (fun i => g (Fin.natAdd p i)) : R) := by
  rw [powerPairing_pair]
  change (powerProduct k I a b
    ((((inhomogeneousCupPairing G k (powerCoefficient k α I hI a)
      (powerCoefficient k α I hI b)).pair p q).hom (x ⊗ₜ[k] y)) g) : R) = _
  rw [inhomogeneousCupPairing_apply, powerProduct_tmul_val]
  rfl

/-- The degree-`a` cochain complex of the ideal-power quotient coefficient. -/
abbrev gradedCochains (a : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  inhomogeneousCochains (gradedCoefficient k α I hI a)

/-- The projection from an ideal power to its next-power quotient coefficient. -/
abbrev coefficientProjection (a : ℕ) :
    powerCoefficient k α I hI a ⟶ gradedCoefficient k α I hI a :=
  (powerQuotientRow k α I hI a).g

/-- The coefficient projection as a map of the cochain complexes. -/
def cochainProjection (a : ℕ) : powerCochains k G α I hI a ⟶ gradedCochains k G α I hI a :=
  (cochainsFunctor k G).map (coefficientProjection k G α I hI a)

/-- The cup pairing contracted by multiplication of the ideal-power quotient coefficients. -/
def gradedPairing (a b : ℕ) : HomologicalComplex.CochainGradedPairing
    (gradedCochains k G α I hI a) (gradedCochains k G α I hI b)
    (gradedCochains k G α I hI (a + b)) :=
  (inhomogeneousCupPairing G k (gradedCoefficient k α I hI a)
    (gradedCoefficient k α I hI b)).whisker (𝟙 _) (𝟙 _)
      ((cochainsFunctor k G).map (Rep.ofHom (gradedProductIntertwining α I hI a b)))

/-- The quotient-coefficient component is the cup component followed by the
 quotient multiplication on cochains. -/
@[simp] theorem gradedPairing_pair (a b p q : ℕ) :
    (gradedPairing k G α I hI a b).pair p q =
      (inhomogeneousCupPairing G k (gradedCoefficient k α I hI a)
        (gradedCoefficient k α I hI b)).pair p q ≫
      ((cochainsFunctor k G).map (Rep.ofHom (gradedProductIntertwining α I hI a b))).f
        (p + q) := by
  simp [gradedPairing, HomologicalComplex.CochainGradedPairing.whisker_pair]

/-- Quotient projections commute with the ideal-power coefficient multiplication. -/
theorem coefficientProjection_product (a b : ℕ) :
    powerMultiplication k G α I hI a b ≫ coefficientProjection k G α I hI (a + b) =
      (coefficientProjection k G α I hI a ⊗ₘ coefficientProjection k G α I hI b) ≫
        Rep.ofHom (gradedProductIntertwining α I hI a b) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro x y
  rfl

/-- Reducing both filtered cochains commutes with their contracted cup multiplication. -/
theorem cochainProjection_pairing (a b p q : ℕ) :
    (powerPairing k G α I hI a b).pair p q ≫
        (cochainProjection k G α I hI (a + b)).f (p + q) =
      ((cochainProjection k G α I hI a).f p ⊗ₘ
        (cochainProjection k G α I hI b).f q) ≫
        (gradedPairing k G α I hI a b).pair p q := by
  simpa only [powerPairing, gradedPairing, cochainProjection] using
    contractedCochainPairing_naturality k G (powerMultiplication k G α I hI a b)
      (Rep.ofHom (gradedProductIntertwining α I hI a b))
      (coefficientProjection k G α I hI a) (coefficientProjection k G α I hI b)
      (coefficientProjection k G α I hI (a + b))
      (coefficientProjection_product k G α I hI a b) p q

end groupCohomology.IdealPowerFiltration

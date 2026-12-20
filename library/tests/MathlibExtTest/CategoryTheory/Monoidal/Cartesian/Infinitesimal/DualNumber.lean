/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
public import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.KockLawvere

/-!
Consumer tests for the dual numbers and the Kock–Lawvere axiom. Without the axiom: the explicit
multiplication `(a, b) * (c, e) = (a * c, a * e + b * c)` of the ring object, its identification
with Mathlib's `DualNumber (T ⟶ R)` at every parameter object (with `eps R ↦ DualNumber.eps`),
the scalar inclusion, and the ring morphism `α : R[ε] ⟶ R^D`, which sends `ε` to the coordinate
function. Under the named axiom, for an abstract ring object: the inverse `α⁻¹`, evaluation at
`0_D`, and the product rule for slopes. In `Type` over `ZMod 4`: `(1 + ε)^2 = 1 + 2ε`,
`(1 + 2ε)^2 = 1`, and `α` is a morphism of `R`-algebras that is not an isomorphism.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed
open CartesianMonoidalCategory (fst snd toUnit lift)
open scoped AddMonObj MonObj RingObj CommRingObj CategoryTheory.MonoidalClosed.Pointwise

universe v u

noncomputable section

namespace DualNumberTest

open dualNumberObj

section Ring

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R]

example (T : C) : CommRing (T ⟶ dualNumberObj R) := inferInstance

example : CommRingObj (dualNumberObj R) := commRingObj R

example : RingObj (dualNumberObj R) := ringObj R

example : MonObj (dualNumberObj R) := monObj R

example : AddGrpObj (dualNumberObj R) := addGrpObj R

example : IsCommMonObj (dualNumberObj R) ∧ IsCommAddMonObj (dualNumberObj R) :=
  ⟨isCommMonObj R, isCommAddMonObj R⟩

/-- The represented presheaf is `T ↦ DualNumber (T ⟶ R)`, and the representation sends `x` to its
two coefficients. -/
example (T : C) : (presheaf R).obj (Opposite.op T) = CommRingCat.of (DualNumber (T ⟶ R)) :=
  rfl

example {T : C} (x : T ⟶ dualNumberObj R) :
    (representableBy R).homEquiv x = (x ≫ fstHom R, x ≫ sndHom R) :=
  rfl

/-- The multiplication of the ring object is `(a, b) * (c, e) = (a * c, a * e + b * c)`. -/
example :
    (MonObj.mul : dualNumberObj R ⊗ dualNumberObj R ⟶ dualNumberObj R) =
      mk ((fst _ _ ≫ fstHom R) * (snd _ _ ≫ fstHom R))
        ((fst _ _ ≫ fstHom R) * (snd _ _ ≫ sndHom R) +
          (fst _ _ ≫ sndHom R) * (snd _ _ ≫ fstHom R)) := by
  rw [← mk_mul_mk, mk_fstHom_sndHom, mk_fstHom_sndHom, Hom.mul_def,
    CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]

example {T : C} (a b c e : T ⟶ R) :
    mk a b * mk c e = mk (a * c) (a * e + b * c) ∧ mk a b + mk c e = mk (a + c) (b + e) :=
  ⟨mk_mul_mk a b c e, mk_add_mk a b c e⟩

example (T : C) : (1 : T ⟶ dualNumberObj R) = mk 1 0 ∧ (0 : T ⟶ dualNumberObj R) = mk 0 0 :=
  ⟨one_eq_mk T, zero_eq_mk T⟩

/-- At every parameter object the generalized elements are Mathlib's dual numbers. -/
example {T : C} (a b : T ⟶ R) : homRingEquiv R T (mk a b) = (a, b) :=
  homRingEquiv_mk a b

example {T : C} (z : DualNumber (T ⟶ R)) : (homRingEquiv R T).symm z = mk z.fst z.snd :=
  homRingEquiv_symm_apply R T z

example {T : C} (x : T ⟶ dualNumberObj R) :
    homRingEquiv R T x = (x ≫ fstHom R, x ≫ sndHom R) :=
  homRingEquiv_apply R T x

example : homRingEquiv R (𝟙_ C) (eps R) = DualNumber.eps :=
  homRingEquiv_mk 0 1

example {T T' : C} (q : T' ⟶ T) (a b : T ⟶ R) :
    homRingEquiv R T' (q ≫ mk a b) = (q ≫ a, q ≫ b) := by
  rw [homRingEquiv_comp, homRingEquiv_mk]
  rfl

example {T T' : C} (q : T' ⟶ T) (a b : T ⟶ R) : q ≫ mk a b = mk (q ≫ a) (q ≫ b) :=
  CartesianMonoidalCategory.comp_lift q a b

example {T : C} (x y : T ⟶ dualNumberObj R) (h₁ : x ≫ fstHom R = y ≫ fstHom R)
    (h₂ : x ≫ sndHom R = y ≫ sndHom R) : x = y :=
  hom_ext h₁ h₂

example : eps R * eps R = 0 := eps_mul_eps R

/-- The scalar inclusion and the constant coefficient are ring morphisms. -/
example {T : C} (r s : T ⟶ R) : (r * s) ≫ inl R = (r ≫ inl R) * (s ≫ inl R) :=
  MonObj.mul_comp r s _

example {T : C} (r : T ⟶ R) : r ≫ inl R = mk r 0 := comp_inl r

example {T : C} (x y : T ⟶ dualNumberObj R) :
    (x * y) ≫ fstHom R = (x ≫ fstHom R) * (y ≫ fstHom R) :=
  MonObj.mul_comp x y _

example : inl R ≫ fstHom R = 𝟙 R := mk_fstHom _ _

end Ring

section Map

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)]

example {T : C} (a b : T ⟶ R) :
    uncurry (mk a b ≫ kockLawvereHom R) =
      snd _ T ≫ a + (fst _ T ≫ firstOrderInfinitesimals.ι R) * (snd _ T ≫ b) :=
  uncurry_mk_comp_kockLawvereHom a b

/-- Without the axiom, `α` is multiplicative, sends scalars to constants and `ε` to the
coordinate function, which therefore squares to zero. -/
example {T : C} (x y : T ⟶ dualNumberObj R) :
    (x * y) ≫ kockLawvereHom R = (x ≫ kockLawvereHom R) * (y ≫ kockLawvereHom R) :=
  MonObj.mul_comp x y _

example : inl R ≫ kockLawvereHom R = const _ R := inl_comp_kockLawvereHom R

example : curry' (firstOrderInfinitesimals.ι R) * curry' (firstOrderInfinitesimals.ι R) = 0 := by
  rw [← eps_comp_kockLawvereHom, ← MonObj.mul_comp, eps_mul_eps, AddMonObj.zero_comp]

example : (kockLawvereAlgHom R).right.hom = kockLawvereHom R :=
  kockLawvereAlgHom_right_hom R

example : IsIso (kockLawvereAlgHom R) ↔ KockLawvere R :=
  isIso_kockLawvereAlgHom_iff R

variable [KockLawvere R]

example : IsIso (kockLawvereAlgHom R) := (isIso_kockLawvereAlgHom_iff R).2 inferInstance

/-- Under the axiom, the inverse `α⁻¹` is a ring morphism with coordinates the constant part and
the slope, and sends constants to scalars. -/
example {T : C} (f g : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    (f * g) ≫ inv (kockLawvereHom R) =
      (f ≫ inv (kockLawvereHom R)) * (g ≫ inv (kockLawvereHom R)) :=
  MonObj.mul_comp f g _

example {T : C} (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    f ≫ inv (kockLawvereHom R) = mk (f ≫ KockLawvere.constantPart R) (f ≫ KockLawvere.slope R) :=
  comp_inv_kockLawvereHom f

example : inv (kockLawvereHom R) ≫ fstHom R = evalAt (firstOrderInfinitesimals.zero R) R := by
  rw [inv_kockLawvereHom_comp_fstHom, KockLawvere.constantPart_eq_evalAt]

example : inv (kockLawvereHom R) ≫ sndHom R = KockLawvere.slope R := inv_kockLawvereHom_comp_sndHom

example : const _ R ≫ inv (kockLawvereHom R) = inl R := const_comp_inv_kockLawvereHom

example : const _ R ≫ KockLawvere.constantPart R = 𝟙 R ∧ const _ R ≫ KockLawvere.slope R = 0 :=
  ⟨KockLawvere.const_comp_constantPart, KockLawvere.const_comp_slope⟩

/-- The product rule and linearity of slopes, at arbitrary parameters. -/
example {T : C} (f g : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    (f * g) ≫ KockLawvere.slope R =
      (f ≫ KockLawvere.constantPart R) * (g ≫ KockLawvere.slope R) +
        (f ≫ KockLawvere.slope R) * (g ≫ KockLawvere.constantPart R) :=
  KockLawvere.mul_comp_slope f g

example {T : C} (f g : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    (f * g) ≫ KockLawvere.constantPart R =
        (f ≫ KockLawvere.constantPart R) * (g ≫ KockLawvere.constantPart R) ∧
      (f + g) ≫ KockLawvere.slope R = f ≫ KockLawvere.slope R + g ≫ KockLawvere.slope R :=
  ⟨KockLawvere.mul_comp_constantPart f g, KockLawvere.add_comp_slope f g⟩

example {T : C} (r : T ⟶ R) (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    ((r ≫ const _ R) * f) ≫ KockLawvere.slope R = r * (f ≫ KockLawvere.slope R) :=
  KockLawvere.const_mul_comp_slope r f

/-- The coordinate function `d ↦ d` has constant part `0` and slope `1`. -/
theorem curry'_ι_comp_constantPart :
    curry' (firstOrderInfinitesimals.ι R) ≫ KockLawvere.constantPart R = 0 := by
  rw [← eps_comp_kockLawvereHom, Category.assoc, ← inv_kockLawvereHom_comp_fstHom,
    IsIso.hom_inv_id_assoc, eps, mk_fstHom]

theorem curry'_ι_comp_slope : curry' (firstOrderInfinitesimals.ι R) ≫ KockLawvere.slope R = 1 := by
  rw [← eps_comp_kockLawvereHom, Category.assoc, ← inv_kockLawvereHom_comp_sndHom,
    IsIso.hom_inv_id_assoc, eps, mk_sndHom]

/-- By the product rule, the square of the coordinate function has slope `0 * 1 + 1 * 0 = 0`. -/
example :
    (curry' (firstOrderInfinitesimals.ι R) * curry' (firstOrderInfinitesimals.ι R)) ≫
      KockLawvere.slope R = 0 := by
  rw [KockLawvere.mul_comp_slope, curry'_ι_comp_constantPart, curry'_ι_comp_slope, zero_mul,
    mul_zero, add_zero]

end Map

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

/-- In `Type` over `ZMod 4`: `(1 + ε) * (1 + ε) = 1 + 2ε` and `(1 + 2ε) * (1 + 2ε) = 1`. -/
example : mk (1 : 𝟙_ Type ⟶ ZMod 4) 1 * mk 1 1 = mk 1 SquareZeroTest.two := by
  rw [mk_mul_mk, mul_one]
  congr 1

example : mk (1 : 𝟙_ Type ⟶ ZMod 4) SquareZeroTest.two * mk 1 SquareZeroTest.two = 1 := by
  simp only [mk_mul_mk, one_mul, mul_one, one_eq_mk]
  congr 1
  ext u
  change (2 : ZMod 4) + 2 = 0
  decide

/-- Over `ZMod 4` in `Type`, `α : R[ε] ⟶ R^D` is a morphism of `R`-algebras but not an
isomorphism. -/
example : ¬ IsIso (kockLawvereAlgHom (ZMod 4)) := by
  rw [isIso_kockLawvereAlgHom_iff]
  exact KockLawvereTest.not_kockLawvere_zmod

end Types

end DualNumberTest

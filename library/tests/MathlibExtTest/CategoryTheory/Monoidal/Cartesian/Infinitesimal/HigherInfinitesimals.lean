/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber

/-!
Consumer checks for the classifications and coordinate comparisons for `D_r` and `D_r(n)`.
For the distinction between `D(2)` and `D × D`, the two separate generators of the iterated
dual numbers over `ZMod 2` square to zero but have nonzero product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj DualNumber

namespace HigherInfinitesimalsTest

section Abstract

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasFiniteProducts C] [HasEqualizers C]

example {T : C} (d : T ⟶ higherInfinitesimals R 2) : (d ≫ higherInfinitesimals.ι R 2) ^ 3 = 0 :=
  (higherInfinitesimals.homEquiv R 2 T d).2

example {S T : C} (q : S ⟶ T) (d : T ⟶ higherInfinitesimals R 2) :
    (higherInfinitesimals.homEquiv R 2 S (q ≫ d)).1 =
      q ≫ (higherInfinitesimals.homEquiv R 2 T d).1 :=
  higherInfinitesimals.homEquiv_comp R 2 q d

example {T : C} (d : T ⟶ R) (hd : d ^ 3 = 0) :
    (higherInfinitesimals.homEquiv R 2 T).symm ⟨d, hd⟩ ≫ higherInfinitesimals.ι R 2 = d :=
  higherInfinitesimals.lift_ι R 2 d hd

example : (higherInfinitesimals.oneIso R).hom ≫ firstOrderInfinitesimals.ι R =
    higherInfinitesimals.ι R 1 := by simp

example : (higherInfinitesimals.oneIso R).inv ≫ higherInfinitesimals.ι R 1 =
    firstOrderInfinitesimals.ι R := by simp

example : (higherInfinitesimals.zeroIso R).inv ≫ higherInfinitesimals.ι R 0 = 0 := by simp

example {T : C} (z : T ⟶ higherInfinitesimalsTuple R 2 2) :
    let x := (higherInfinitesimalsTuple.homEquiv R 2 2 T z).1
    x 0 * x 1 * x 0 = 0 := by
  let z' := higherInfinitesimalsTuple.homEquiv R 2 2 T z
  simpa [Fin.prod_univ_three, mul_assoc] using z'.2 ![0, 1, 0]

example {T : C} (z : T ⟶ higherInfinitesimalsTuple R 2 2) :
    let x := (higherInfinitesimalsTuple.homEquiv R 2 2 T z).1
    x 0 ^ 2 * x 1 = 0 := by
  let classified := higherInfinitesimalsTuple.homEquiv R 2 2 T z
  have hm := (forall_prod_comp_eq_zero_iff_forall_prod_pow_eq_zero classified.1).mp classified.2
    ![2, 1] (by simp [Fin.sum_univ_two])
  simpa [Fin.prod_univ_two] using hm

example {S T : C} (q : S ⟶ T) (z : T ⟶ pairwiseInfinitesimals R 2) :
    (pairwiseInfinitesimals.homEquiv R 2 S (q ≫ z)).1 =
      fun i ↦ q ≫ (pairwiseInfinitesimals.homEquiv R 2 T z).1 i :=
  pairwiseInfinitesimals.homEquiv_comp R 2 q z

example {T : C} (x : Fin 2 → (T ⟶ R)) (hx : ∀ i j, x i * x j = 0) :
    (pairwiseInfinitesimals.homEquiv R 2 T
      ((pairwiseInfinitesimals.homEquiv R 2 T).symm ⟨x, hx⟩)).1 1 = x 1 := by
  simp

example (n : ℕ) (i : Fin n) :
    (higherInfinitesimalsTuple.zeroIso R n).inv ≫ higherInfinitesimalsTuple.coord R 0 n i = 0 := by
  simp

example (order : ℕ) : (higherInfinitesimalsTuple.arityOneIso R order).hom ≫
    higherInfinitesimals.ι R order = higherInfinitesimalsTuple.coord R order 1 0 := by simp

example (order : ℕ) (i : Fin 1) : (higherInfinitesimalsTuple.arityOneIso R order).inv ≫
    higherInfinitesimalsTuple.coord R order 1 i = higherInfinitesimals.ι R order := by simp

example : Mono (higherInfinitesimalsTuple.toPower R 2 2) := inferInstance

end Abstract

section ChosenTuple

open CartesianMonoidalCategory (toUnit)

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (order n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (order + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations order n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (order + 1) → Fin n))]

/-- With just the products and equalizer of the diagram, the inverse classifier realizes
any solution with its prescribed coordinates. -/
example {T : C} (x : Fin n → (T ⟶ R))
    (hx : ∀ a : Fin (order + 1) → Fin n, (∏ index, x (a index)) = 0) (i : Fin n) :
    (higherInfinitesimalsTuple.homEquiv R order n T).symm ⟨x, hx⟩ ≫
      higherInfinitesimalsTuple.coord R order n i = x i :=
  higherInfinitesimalsTuple.lift_coord R order n x hx i

example {S T : C} (q : S ⟶ T) (z : T ⟶ higherInfinitesimalsTuple R order n) :
    (higherInfinitesimalsTuple.homEquiv R order n S (q ≫ z)).1 =
      fun i ↦ q ≫ (higherInfinitesimalsTuple.homEquiv R order n T z).1 i :=
  higherInfinitesimalsTuple.homEquiv_comp R order n q z

end ChosenTuple

section ChosenPairwise

open CartesianMonoidalCategory (toUnit)

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (1 + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 1 n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (1 + 1) → Fin n))]
  [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [HasProduct (fun _ : Fin n ↦ firstOrderInfinitesimals R)]

/-- The pairwise comparison needs only the two defining equalizers and the three displayed
products, without any intervening product of higher infinitesimals. -/
example (i : Fin n) :
    pairwiseInfinitesimals.toPower R n ≫ Pi.π (fun _ : Fin n ↦ firstOrderInfinitesimals R) i ≫
      firstOrderInfinitesimals.ι R = higherInfinitesimalsTuple.coord R 1 n i :=
  pairwiseInfinitesimals.toPower_coord R n i

end ChosenPairwise

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Inner := DualNumber (ZMod 2)
private abbrev XY := DualNumber Inner

private def innerEpsilon : Inner := TrivSqZeroExt.inr 1
private def epsilon : XY := TrivSqZeroExt.inl innerEpsilon
private def eta : XY := TrivSqZeroExt.inr 1

/-- The iterated dual-number ring has `2 = 0` and `1 ≠ 0`. -/
example : (2 : XY) = 0 ∧ (1 : XY) ≠ 0 := ⟨rfl, one_ne_zero⟩

private theorem epsilon_sq : epsilon * epsilon = 0 := by
  have hinner : innerEpsilon * innerEpsilon = 0 := TrivSqZeroExt.inr_mul_inr (ZMod 2) _ _
  calc
    epsilon * epsilon = (TrivSqZeroExt.inl (innerEpsilon * innerEpsilon) : XY) :=
      TrivSqZeroExt.inl_mul_inl Inner innerEpsilon innerEpsilon
    _ = 0 := by rw [hinner, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem epsilon_mul_eta_ne_zero : epsilon * eta ≠ 0 := by
  rw [epsilon, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  intro h
  have hh := congrArg (fun value : XY ↦ TrivSqZeroExt.snd (TrivSqZeroExt.snd value)) h
  simp [innerEpsilon] at hh

private def epsilonPoint : 𝟙_ Type ⟶ XY := ↾fun _ ↦ epsilon
private def etaPoint : 𝟙_ Type ⟶ XY := ↾fun _ ↦ eta

private theorem epsilonPoint_sq : epsilonPoint * epsilonPoint = 0 :=
  ConcreteCategory.hom_ext _ _ (fun _ ↦ epsilon_sq)

private theorem etaPoint_sq : etaPoint * etaPoint = 0 :=
  ConcreteCategory.hom_ext _ _ (fun _ ↦ eta_sq)

private def squareTuple : 𝟙_ Type ⟶ ∏ᶜ fun _ : Fin 2 ↦ firstOrderInfinitesimals XY :=
  Pi.lift ![firstOrderInfinitesimals.lift epsilonPoint epsilonPoint_sq,
    firstOrderInfinitesimals.lift etaPoint etaPoint_sq]

private theorem squareTuple_coord_zero :
    squareTuple ≫ Pi.π (fun _ : Fin 2 ↦ firstOrderInfinitesimals XY) 0 ≫
      firstOrderInfinitesimals.ι XY = epsilonPoint := by
  rw [squareTuple, Pi.lift_comp_π_assoc]
  exact firstOrderInfinitesimals.lift_ι epsilonPoint epsilonPoint_sq

private theorem squareTuple_coord_one :
    squareTuple ≫ Pi.π (fun _ : Fin 2 ↦ firstOrderInfinitesimals XY) 1 ≫
      firstOrderInfinitesimals.ι XY = etaPoint := by
  rw [squareTuple, Pi.lift_comp_π_assoc]
  exact firstOrderInfinitesimals.lift_ι etaPoint etaPoint_sq

/-- The square-zero pair `(ε, η)` gives a point of `D^2` outside the image of `D(2)`. -/
private theorem squareTuple_not_in_image : ¬ ∃ z : 𝟙_ Type ⟶ pairwiseInfinitesimals XY 2,
    z ≫ pairwiseInfinitesimals.toPower XY 2 = squareTuple := by
  rintro ⟨z, hz⟩
  have hε := hz =≫ Pi.π (fun _ : Fin 2 ↦ firstOrderInfinitesimals XY) 0 ≫ firstOrderInfinitesimals.ι XY
  have hη := hz =≫ Pi.π (fun _ : Fin 2 ↦ firstOrderInfinitesimals XY) 1 ≫ firstOrderInfinitesimals.ι XY
  rw [Category.assoc, pairwiseInfinitesimals.toPower_coord, squareTuple_coord_zero] at hε
  rw [Category.assoc, pairwiseInfinitesimals.toPower_coord, squareTuple_coord_one] at hη
  have h := (pairwiseInfinitesimals.homEquiv XY 2 (𝟙_ Type) z).2 0 1
  change (z ≫ higherInfinitesimalsTuple.coord XY 1 2 0) *
    (z ≫ higherInfinitesimalsTuple.coord XY 1 2 1) = 0 at h
  rw [hε, hη] at h
  exact epsilon_mul_eta_ne_zero (ConcreteCategory.congr_hom h PUnit.unit)

/-- For the iterated dual numbers over `ZMod 2`, the comparison `D(2) ⟶ D^2` is not epi. -/
theorem not_epi_toPower_XY :
    ¬ Epi (pairwiseInfinitesimals.toPower (DualNumber (DualNumber (ZMod 2))) 2) := by
  intro h
  obtain ⟨z, hz⟩ := (epi_iff_surjective _).mp h (squareTuple PUnit.unit)
  apply squareTuple_not_in_image
  refine ⟨↾fun _ ↦ z, ConcreteCategory.hom_ext _ _ (fun parameter ↦ ?_)⟩
  cases parameter
  exact hz

end Types

end HigherInfinitesimalsTest

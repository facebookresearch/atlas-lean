/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProduct
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Integer-indexed triangular products with a genuine lower support bound

The full integer product of a family zero below r0 is the Nat product of its
original positive rows r0+n. The limiting fan and indexNatIso are earned from
native product universality and the actual zero objects, not supplied as data.
The original166 triangular Iso then gives its integer-indexed counterpart and
coordinate formulas, with no new inverse recursion or finite-prefix work.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- The actual positive-row number at an integer above its lower bound. -/
def positiveIndex (r₀ i : ℤ) : ℕ := (i - r₀).toNat

theorem positiveIndex_eq (r₀ i : ℤ) (hi : r₀ ≤ i) :
    r₀ + (positiveIndex r₀ i : ℤ) = i := by
  dsimp [positiveIndex]
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- The actual family of positive integer rows, without a new datatype. -/
abbrev positiveFamily (r₀ : ℤ) (X : ℤ → C) : ℕ → C := fun n => X (r₀ + (n : ℤ))

/-- Extend any positive cone to the full integer family by its unique zero lower rows. -/
def extendPositiveRow (r₀ : ℤ) (X : ℤ → C) (A : C)
    (f : ∀ n, A ⟶ positiveFamily r₀ X n) (i : ℤ) : A ⟶ X i :=
  if hi : r₀ ≤ i then
    f (positiveIndex r₀ i) ≫ eqToHom (congrArg X (positiveIndex_eq r₀ i hi))
  else 0

theorem extendPositiveRow_positive (r₀ : ℤ) (X : ℤ → C) (A : C)
    (f : ∀ n, A ⟶ positiveFamily r₀ X n) (n : ℕ) :
    extendPositiveRow r₀ X A f (r₀ + (n : ℤ)) = f n := by
  have hi : r₀ ≤ r₀ + (n : ℤ) := by omega
  have hn : positiveIndex r₀ (r₀ + (n : ℤ)) = n := by dsimp [positiveIndex]; omega
  simp [extendPositiveRow, hi, hn]

/-- The positive projections of the GIVEN full integer product form the original cone. -/
def positiveProductFan (r₀ : ℤ) (X : ℤ → C) [HasProduct X] :
    Fan (positiveFamily r₀ X) := Fan.mk (∏ᶜ X) (fun n => Pi.π X (r₀ + (n : ℤ)))

/-- Actual lower-row zero objects earn the positive product universal property. -/
def positiveProductFanIsLimit (r₀ : ℤ) (X : ℤ → C) [HasProduct X]
    (hx : ∀ i : ℤ, i < r₀ → IsZero (X i)) : IsLimit (positiveProductFan r₀ X) :=
  Fan.IsLimit.mk _
    (fun s => Pi.lift (extendPositiveRow r₀ X s.pt s.proj))
    (fun s n => by
      change Pi.lift (extendPositiveRow r₀ X s.pt s.proj) ≫ Pi.π X (r₀ + (n : ℤ)) = s.proj n
      rw [Pi.lift_comp_π]
      exact extendPositiveRow_positive r₀ X s.pt s.proj n)
    (fun s m hm => by
      let m' : s.pt ⟶ ∏ᶜ X := m
      change m' = Pi.lift (extendPositiveRow r₀ X s.pt s.proj)
      change ∀ n : ℕ, m' ≫ Pi.π X (r₀ + (n : ℤ)) = s.proj n at hm
      apply Pi.hom_ext (f := X)
      intro i
      rw [Pi.lift_comp_π]
      by_cases hi : r₀ ≤ i
      · let n := positiveIndex r₀ i
        let e : X (r₀ + (n : ℤ)) = X i := congrArg X (positiveIndex_eq r₀ i hi)
        have hπ : Pi.π X (r₀ + (n : ℤ)) ≫ eqToHom e = Pi.π X i :=
          Pi.π_comp_eqToHom X (positiveIndex_eq r₀ i hi)
        calc
          m' ≫ Pi.π X i = m' ≫ (Pi.π X (r₀ + (n : ℤ)) ≫ eqToHom e) :=
            congrArg (fun p : ∏ᶜ X ⟶ X i => m' ≫ p) hπ.symm
          _ = (m' ≫ Pi.π X (r₀ + (n : ℤ))) ≫ eqToHom e := (Category.assoc _ _ _).symm
          _ = s.proj n ≫ eqToHom e :=
            congrArg (fun p : s.pt ⟶ X (r₀ + (n : ℤ)) => p ≫ eqToHom e) (hm n)
          _ = _ := by simp only [extendPositiveRow, dite_eq_left hi, n] <;> rfl
      · exact (hx i (by omega)).eq_of_tgt _ _)

/-- The actual full product and lower-row vanishing give the specified positive product. -/
def positiveFamilyHasProduct (r₀ : ℤ) (X : ℤ → C) [HasProduct X]
    (hx : ∀ i : ℤ, i < r₀ → IsZero (X i)) : HasProduct (positiveFamily r₀ X) :=
  HasLimit.mk ⟨positiveProductFan r₀ X, positiveProductFanIsLimit r₀ X hx⟩

section IndexIso

variable (r₀ : ℤ) (X : ℤ → C) [HasProduct X]
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))

/-- The full integer product has the EARNED Nat indexing Iso from its original positive cone. -/
def indexNatIso : ∏ᶜ X ≅
    @piObj ℕ C _ (positiveFamily r₀ X) (positiveFamilyHasProduct r₀ X hx) := by
  letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
  exact IsLimit.conePointUniqueUpToIso (positiveProductFanIsLimit r₀ X hx)
    (productIsProduct (positiveFamily r₀ X))

@[reassoc (attr := simp)]
theorem indexNatIso_hom_π (n : ℕ) :
    (indexNatIso r₀ X hx).hom ≫
        (@Pi.π ℕ C _ (positiveFamily r₀ X) (positiveFamilyHasProduct r₀ X hx) n) =
      Pi.π X (r₀ + (n : ℤ)) := by
  letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
  exact IsLimit.conePointUniqueUpToIso_hom_comp (positiveProductFanIsLimit r₀ X hx)
    (productIsProduct (positiveFamily r₀ X)) (Discrete.mk n)

@[reassoc (attr := simp)]
theorem indexNatIso_inv_π (n : ℕ) :
    (indexNatIso r₀ X hx).inv ≫ Pi.π X (r₀ + (n : ℤ)) =
      @Pi.π ℕ C _ (positiveFamily r₀ X) (positiveFamilyHasProduct r₀ X hx) n := by
  letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
  exact IsLimit.conePointUniqueUpToIso_inv_comp (positiveProductFanIsLimit r₀ X hx)
    (productIsProduct (positiveFamily r₀ X)) (Discrete.mk n)

end IndexIso

section IndexFamilies

variable (r₀ : ℤ) (X X' : ℤ → C) [HasProduct X] [HasProduct X']
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hx' : ∀ i : ℤ, i < r₀ → IsZero (X' i)) (x : ∀ i, X i ⟶ X' i)

/-- The computed indexing Iso is natural under actual full-integer family morphisms. -/
@[reassoc]
theorem indexNatIso_naturality :
    Pi.map x ≫ (indexNatIso r₀ X' hx').hom =
      (indexNatIso r₀ X hx).hom ≫
        @Pi.map ℕ C _ (positiveFamily r₀ X) (positiveFamily r₀ X')
          (positiveFamilyHasProduct r₀ X hx) (positiveFamilyHasProduct r₀ X' hx')
          (fun n => x (r₀ + (n : ℤ))) := by
  letI : HasProduct (positiveFamily r₀ X') := positiveFamilyHasProduct r₀ X' hx'
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, indexNatIso_hom_π, Pi.map_π,
    indexNatIso_hom_π_assoc, Pi.map_π_assoc]

end IndexFamilies

section IntegerTriangular

variable (r₀ : ℤ) (X Y : ℤ → C) [HasProduct X] [HasProduct Y]
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hy : ∀ i : ℤ, i < r₀ → IsZero (Y i))
  (d : ∀ n : ℕ, X (r₀ + (n : ℤ)) ≅ Y (r₀ + (n : ℤ)))
  (a : ∀ n, (k : Fin n) → X (r₀ + (k.val : ℤ)) ⟶ Y (r₀ + (n : ℤ)))

/-- Reindex the SAME original Nat triangular Iso to the two full integer products. -/
def integerLowerTriangularIso : ∏ᶜ X ≅ ∏ᶜ Y := by
  letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
  letI : HasProduct (positiveFamily r₀ Y) := positiveFamilyHasProduct r₀ Y hy
  exact indexNatIso r₀ X hx ≪≫
    lowerTriangularIso (positiveFamily r₀ X) (positiveFamily r₀ Y) d a ≪≫
      (indexNatIso r₀ Y hy).symm

/-- The original finite earlier-row formula holds at each actual integer r0+n. -/
@[reassoc]
theorem integerLowerTriangularIso_hom_π (n : ℕ) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ Pi.π Y (r₀ + (n : ℤ)) =
      Pi.π X (r₀ + (n : ℤ)) ≫ (d n).hom +
        ∑ k : Fin n, Pi.π X (r₀ + (k.val : ℤ)) ≫ a n k := by
  simp only [integerLowerTriangularIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    indexNatIso_inv_π, lowerTriangularIso_hom_π, Preadditive.comp_add,
    Preadditive.comp_sum, indexNatIso_hom_π_assoc]

/-- The actual inverse retains the existing166 recursively earned rows, without a new recursion. -/
@[reassoc]
theorem integerLowerTriangularIso_inv_π (n : ℕ) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫ Pi.π X (r₀ + (n : ℤ)) =
      (indexNatIso r₀ Y hy).hom ≫
        @lowerTriangularInverseRow C _ _ (positiveFamily r₀ X) (positiveFamily r₀ Y)
          (positiveFamilyHasProduct r₀ Y hy) d a n := by
  simp only [integerLowerTriangularIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    indexNatIso_inv_π, lowerTriangularIso_inv_π]

/-- Lower target rows are the original unique zero morphisms. -/
theorem integerLowerTriangularIso_hom_π_below (i : ℤ) (hi : i < r₀) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ Pi.π Y i = 0 :=
  (hy i hi).eq_zero_of_tgt _

/-- Lower inverse rows are likewise the original unique zero morphisms. -/
theorem integerLowerTriangularIso_inv_π_below (i : ℤ) (hi : i < r₀) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫ Pi.π X i = 0 :=
  (hx i hi).eq_zero_of_tgt _

/-- The first actual inverse integer row is the original first projection and diagonal inverse. -/
theorem integerLowerTriangularIso_inv_first :
    (integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫ Pi.π X r₀ =
      Pi.π Y r₀ ≫ (show Y r₀ ⟶ X r₀ from by
        simpa only [Nat.cast_zero, add_zero] using (d 0).inv) := by
  let i₀ : ℤ := r₀ + ((0 : ℕ) : ℤ)
  let φ : (∏ᶜ Y) ⟶ ∏ᶜ X := (integerLowerTriangularIso r₀ X Y hx hy d a).inv
  letI : HasProduct (positiveFamily r₀ X) := positiveFamilyHasProduct r₀ X hx
  letI : HasProduct (positiveFamily r₀ Y) := positiveFamilyHasProduct r₀ Y hy
  have hrow :
      lowerTriangularInverseRow (positiveFamily r₀ X) (positiveFamily r₀ Y) d a 0 =
        Pi.π (positiveFamily r₀ Y) 0 ≫ (d 0).inv :=
    lowerTriangularInverseRow_zero (positiveFamily r₀ X) (positiveFamily r₀ Y) d a
  have hfirst : φ ≫ Pi.π X i₀ = Pi.π Y i₀ ≫ (d 0).inv := by
    calc
      _ = (indexNatIso r₀ Y hy).hom ≫
          lowerTriangularInverseRow (positiveFamily r₀ X) (positiveFamily r₀ Y) d a 0 :=
        integerLowerTriangularIso_inv_π r₀ X Y hx hy d a 0
      _ = (indexNatIso r₀ Y hy).hom ≫ Pi.π (positiveFamily r₀ Y) 0 ≫ (d 0).inv :=
        congrArg (fun f => (indexNatIso r₀ Y hy).hom ≫ f) hrow
      _ = _ := indexNatIso_hom_π_assoc r₀ Y hy 0 (d 0).inv
  have hi₀ : i₀ = r₀ := by simp only [i₀, Nat.cast_zero, add_zero]
  have transport (i j : ℤ) (e : i = j) (f : Y i ⟶ X i)
      (hf : φ ≫ Pi.π X i = Pi.π Y i ≫ f) :
      φ ≫ Pi.π X j = Pi.π Y j ≫ (congrArg (fun k : ℤ => Y k ⟶ X k) e).mp f := by
    cases e
    exact hf
  exact transport i₀ r₀ hi₀ (d 0).inv hfirst

end IntegerTriangular

end CategoryTheory.Limits.Pi

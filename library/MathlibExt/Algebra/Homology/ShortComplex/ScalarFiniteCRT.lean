/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarFiniteCoprimeProducts

/-!
# Finite scalar CRT with original component readouts

The normalized native binary charts are iterated over the ordered original
scalars. The empty product is the unit scalar, whose torsion and coinvariants
are zero. Every torsion summand retains its original inclusion, and every
coinvariant coordinate retains its original quotient projection. Pairwise
coprimality of the original integers supplies all arithmetic witnesses.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The finite original torsion supports are assembled by native binary biproducts. -/
def scalarFiniteTorsionFactors (M : C) : {n : ℕ} → (Fin n → ℤ) → C
  | 0, _ => 0
  | n + 1, t => kernel (t 0 • 𝟙 M) ⊞ scalarFiniteTorsionFactors M (fun i : Fin n => t i.succ)

/-- The finite original quotient supports are assembled by native binary biproducts. -/
def scalarFiniteCoinvariantFactors (M : C) : {n : ℕ} → (Fin n → ℤ) → C
  | 0, _ => 0
  | n + 1, t => cokernel (t 0 • 𝟙 M) ⊞
      scalarFiniteCoinvariantFactors M (fun i : Fin n => t i.succ)

/-- Repeated normalized native CRT decomposes the actual finite-product torsion. -/
def scalarFiniteTorsionCRT (M : C) : {n : ℕ} → (t : Fin n → ℤ) →
    Pairwise (fun i j => IsCoprime (t i) (t j)) →
      kernel (scalarFiniteProduct t • 𝟙 M) ≅ scalarFiniteTorsionFactors M t
  | 0, _, _ => (scalarTorsion_one_isZero M).isoZero
  | n + 1, t, h => by
    let tail := fun i : Fin n => t i.succ
    let W := scalarPowerBezout (t 0) (scalarFiniteProduct tail) 1 1
      (scalarCoprimeFactors_head_product t h)
    have hw : W.first * t 0 + W.second * scalarFiniteProduct tail = 1 := by
      simpa only [pow_one] using W.identity
    exact scalarTorsionCRT M (t 0) (scalarFiniteProduct tail) W.first W.second hw ≪≫
      biprod.mapIso (Iso.refl _) (scalarFiniteTorsionCRT M tail (scalarCoprimeFactors_tail t h))

/-- Repeated normalized native CRT decomposes the actual finite-product coinvariants. -/
def scalarFiniteCoinvariantCRT (M : C) : {n : ℕ} → (t : Fin n → ℤ) →
    Pairwise (fun i j => IsCoprime (t i) (t j)) →
      cokernel (scalarFiniteProduct t • 𝟙 M) ≅ scalarFiniteCoinvariantFactors M t
  | 0, _, _ => (scalarCoinvariant_one_isZero M).isoZero
  | n + 1, t, h => by
    let tail := fun i : Fin n => t i.succ
    let W := scalarPowerBezout (t 0) (scalarFiniteProduct tail) 1 1
      (scalarCoprimeFactors_head_product t h)
    have hw : W.first * t 0 + W.second * scalarFiniteProduct tail = 1 := by
      simpa only [pow_one] using W.identity
    exact scalarCoinvariantCRT M (t 0) (scalarFiniteProduct tail) W.first W.second hw ≪≫
      biprod.mapIso (Iso.refl _)
        (scalarFiniteCoinvariantCRT M tail (scalarCoprimeFactors_tail t h))

/-- The chosen original torsion support has its native finite summand inclusion. -/
def scalarFiniteTorsionInjection (M : C) : {n : ℕ} → (t : Fin n → ℤ) → (i : Fin n) →
    kernel (t i • 𝟙 M) ⟶ scalarFiniteTorsionFactors M t
  | 0, _, i => Fin.elim0 i
  | n + 1, t, i => Fin.cases biprod.inl
      (fun j => scalarFiniteTorsionInjection M (fun k : Fin n => t k.succ) j ≫ biprod.inr) i

/-- The chosen original quotient support has its native finite coordinate projection. -/
def scalarFiniteCoinvariantProjection (M : C) : {n : ℕ} → (t : Fin n → ℤ) → (i : Fin n) →
    scalarFiniteCoinvariantFactors M t ⟶ cokernel (t i • 𝟙 M)
  | 0, _, i => Fin.elim0 i
  | n + 1, t, i => Fin.cases biprod.fst
      (fun j => biprod.snd ≫ scalarFiniteCoinvariantProjection M (fun k : Fin n => t k.succ) j) i

/-- Every finite torsion summand retains its original inclusion into the object. -/
@[reassoc] theorem scalarFiniteTorsionCRT_injection_ι (M : C) :
    {n : ℕ} → (t : Fin n → ℤ) → (h : Pairwise (fun i j => IsCoprime (t i) (t j))) →
      (i : Fin n) → scalarFiniteTorsionInjection M t i ≫
        (scalarFiniteTorsionCRT M t h).inv ≫ kernel.ι (scalarFiniteProduct t • 𝟙 M) =
          kernel.ι (t i • 𝟙 M)
  | 0, _, _, i => Fin.elim0 i
  | n + 1, t, h, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [scalarFiniteTorsionInjection, scalarFiniteTorsionCRT, Category.assoc,
        scalarTorsionCRT_inl_inv_ι]
    · simp [scalarFiniteTorsionInjection, scalarFiniteTorsionCRT, Category.assoc,
        scalarTorsionCRT_inr_inv_ι,
        scalarFiniteTorsionCRT_injection_ι M (fun k : Fin n => t k.succ)
          (scalarCoprimeFactors_tail t h) j]

/-- Every finite quotient coordinate is its original unscaled quotient projection. -/
@[reassoc] theorem scalarFiniteCoinvariantCRT_π_projection (M : C) :
    {n : ℕ} → (t : Fin n → ℤ) → (h : Pairwise (fun i j => IsCoprime (t i) (t j))) →
      (i : Fin n) → cokernel.π (scalarFiniteProduct t • 𝟙 M) ≫
        (scalarFiniteCoinvariantCRT M t h).hom ≫ scalarFiniteCoinvariantProjection M t i =
          cokernel.π (t i • 𝟙 M)
  | 0, _, _, i => Fin.elim0 i
  | n + 1, t, h, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [scalarFiniteCoinvariantProjection, scalarFiniteCoinvariantCRT, Category.assoc,
        scalarCoinvariantCRT_π_fst]
    · simp [scalarFiniteCoinvariantProjection, scalarFiniteCoinvariantCRT, Category.assoc,
        scalarCoinvariantCRT_π_snd,
        scalarFiniteCoinvariantCRT_π_projection M (fun k : Fin n => t k.succ)
          (scalarCoprimeFactors_tail t h) j]

/-- Native finite torsion inclusions determine a morphism out of all the supports. -/
theorem scalarFiniteTorsionFactors_hom_ext (M : C) {X : C} :
    {n : ℕ} → (t : Fin n → ℤ) →
      (f g : scalarFiniteTorsionFactors M t ⟶ X) →
      (∀ i, scalarFiniteTorsionInjection M t i ≫ f = scalarFiniteTorsionInjection M t i ≫ g) →
        f = g
  | 0, _, f, g, _ => isZero_zero.eq_of_src f g
  | n + 1, t, f, g, h => by
    apply biprod.hom_ext'
    · simpa only [scalarFiniteTorsionInjection] using h 0
    · apply scalarFiniteTorsionFactors_hom_ext M (fun k : Fin n => t k.succ)
      intro i
      simpa only [scalarFiniteTorsionInjection, Category.assoc] using h i.succ

/-- Native finite quotient projections determine a morphism into all the supports. -/
theorem scalarFiniteCoinvariantFactors_hom_ext (M : C) {X : C} :
    {n : ℕ} → (t : Fin n → ℤ) →
      (f g : X ⟶ scalarFiniteCoinvariantFactors M t) →
      (∀ i, f ≫ scalarFiniteCoinvariantProjection M t i =
        g ≫ scalarFiniteCoinvariantProjection M t i) → f = g
  | 0, _, f, g, _ => isZero_zero.eq_of_tgt f g
  | n + 1, t, f, g, h => by
    apply biprod.hom_ext
    · simpa only [scalarFiniteCoinvariantProjection] using h 0
    · apply scalarFiniteCoinvariantFactors_hom_ext M (fun k : Fin n => t k.succ)
      intro i
      simpa only [scalarFiniteCoinvariantProjection, Category.assoc] using h i.succ

/-- Original pairwise coprimality decomposes every selected finite tuple of powers. -/
def scalarFinitePrimaryTorsionCRT (M : C) {n : ℕ} (t : Fin n → ℤ) (r : Fin n → ℕ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) :
    kernel (scalarFiniteProduct (fun i => t i ^ r i) • 𝟙 M) ≅
      scalarFiniteTorsionFactors M (fun i => t i ^ r i) :=
  scalarFiniteTorsionCRT M _ (scalarCoprimeFactors_powers t r h)

/-- Original pairwise coprimality decomposes every selected finite quotient-power tuple. -/
def scalarFinitePrimaryCoinvariantCRT (M : C) {n : ℕ} (t : Fin n → ℤ) (r : Fin n → ℕ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) :
    cokernel (scalarFiniteProduct (fun i => t i ^ r i) • 𝟙 M) ≅
      scalarFiniteCoinvariantFactors M (fun i => t i ^ r i) :=
  scalarFiniteCoinvariantCRT M _ (scalarCoprimeFactors_powers t r h)

end CategoryTheory.ShortComplex

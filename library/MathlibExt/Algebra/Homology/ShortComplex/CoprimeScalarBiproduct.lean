/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarProductLayers

/-!
# Native biproduct charts from coprime exact splittings

The native splitting chart identifies the actual middle object with its first
and third original terms. Forward projection and inverse inclusion laws retain
the computed retraction, original row maps, and computed section. The chart is
natural for every original row map. Scalar-product torsion and coinvariant rows
receive the same derived charts from their primitive Bezout equation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) (hS : S.ShortExact) (n m a b : ℤ)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)

include hS hn hm in
/-- The native chart of the computed splitting retains both original endpoint objects. -/
def coprimeScalarBiproductIso (hbez : a * n + b * m = 1) : S.X₂ ≅ S.X₁ ⊞ S.X₃ :=
  (coprimeScalarSplitting S hS n m a b hn hm hbez).isoBinaryBiproduct

/-- The first forward projection is the computed original retraction. -/
@[reassoc] theorem coprimeScalarBiproductIso_hom_fst (hbez : a * n + b * m = 1) :
    (coprimeScalarBiproductIso S hS n m a b hn hm hbez).hom ≫ biprod.fst =
      (coprimeScalarSplitting S hS n m a b hn hm hbez).r := by
  change biprod.lift _ _ ≫ biprod.fst = _
  exact biprod.lift_fst _ _

/-- The second forward projection is the original third-term projection. -/
@[reassoc] theorem coprimeScalarBiproductIso_hom_snd (hbez : a * n + b * m = 1) :
    (coprimeScalarBiproductIso S hS n m a b hn hm hbez).hom ≫ biprod.snd = S.g := by
  change biprod.lift _ _ ≫ biprod.snd = _
  exact biprod.lift_snd _ _

/-- The first inverse inclusion is the original first-term map. -/
@[reassoc] theorem coprimeScalarBiproductIso_inl_inv (hbez : a * n + b * m = 1) :
    biprod.inl ≫ (coprimeScalarBiproductIso S hS n m a b hn hm hbez).inv = S.f := by
  change biprod.inl ≫ biprod.desc _ _ = _
  exact biprod.inl_desc _ _

/-- The second inverse inclusion is the computed original section. -/
@[reassoc] theorem coprimeScalarBiproductIso_inr_inv (hbez : a * n + b * m = 1) :
    biprod.inr ≫ (coprimeScalarBiproductIso S hS n m a b hn hm hbez).inv =
      (coprimeScalarSplitting S hS n m a b hn hm hbez).s := by
  change biprod.inr ≫ biprod.desc _ _ = _
  exact biprod.inr_desc _ _

/-- The native derived biproduct chart is natural for original exact row maps. -/
@[reassoc] theorem coprimeScalarBiproductIso_naturality
    (T : ShortComplex C) (hT : T.ShortExact)
    (hnT : n • 𝟙 T.X₁ = 0) (hmT : m • 𝟙 T.X₃ = 0)
    (hbez : a * n + b * m = 1) (φ : S ⟶ T) :
    φ.τ₂ ≫ (coprimeScalarBiproductIso T hT n m a b hnT hmT hbez).hom =
      (coprimeScalarBiproductIso S hS n m a b hn hm hbez).hom ≫
        biprod.map φ.τ₁ φ.τ₃ := by
  apply biprod.hom_ext
  · calc
      (φ.τ₂ ≫ (coprimeScalarBiproductIso T hT n m a b hnT hmT hbez).hom) ≫
          biprod.fst = φ.τ₂ ≫ (coprimeScalarSplitting T hT n m a b hnT hmT hbez).r := by
        rw [Category.assoc, coprimeScalarBiproductIso_hom_fst]
      _ = (coprimeScalarSplitting S hS n m a b hn hm hbez).r ≫ φ.τ₁ :=
        coprimeScalarSplitting_r_naturality hS hT φ n m a b hn hnT hm hmT hbez
      _ = ((coprimeScalarBiproductIso S hS n m a b hn hm hbez).hom ≫
          biprod.map φ.τ₁ φ.τ₃) ≫ biprod.fst := by
        rw [Category.assoc, biprod.map_fst, ← Category.assoc,
          coprimeScalarBiproductIso_hom_fst]
  · calc
      (φ.τ₂ ≫ (coprimeScalarBiproductIso T hT n m a b hnT hmT hbez).hom) ≫
          biprod.snd = φ.τ₂ ≫ T.g := by
        rw [Category.assoc, coprimeScalarBiproductIso_hom_snd]
      _ = S.g ≫ φ.τ₃ := φ.comm₂₃
      _ = ((coprimeScalarBiproductIso S hS n m a b hn hm hbez).hom ≫
          biprod.map φ.τ₁ φ.τ₃) ≫ biprod.snd := by
        rw [Category.assoc, biprod.map_snd, ← Category.assoc,
          coprimeScalarBiproductIso_hom_snd]

/-- Coprime scalar-product torsion has its native original-endpoint biproduct chart. -/
def scalarProductKernelBiproductIso (M : C) (hbez : a * n + b * m = 1) :
    kernel ((n * m) • 𝟙 M) ≅ kernel (n • 𝟙 M) ⊞ kernel (m • 𝟙 M) :=
  (scalarProductKernelRow_coprimeSplitting M n m a b hbez).isoBinaryBiproduct

/-- Coprime scalar-product coinvariants have their native original-endpoint chart. -/
def scalarProductCokernelBiproductIso (M : C) (hbez : a * n + b * m = 1) :
    cokernel ((n * m) • 𝟙 M) ≅ cokernel (n • 𝟙 M) ⊞ cokernel (m • 𝟙 M) :=
  (scalarProductCokernelRow_coprimeSplitting M n m a b hbez).isoBinaryBiproduct

end CategoryTheory.ShortComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarSupports
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Extending arbitrary middle maps between coprime exact rows

An arbitrary map between middle objects has zero first-to-third cross term
when the original source first term and target third term have coprime scalar
annihilators. Native exactness then gives a unique full row map with that middle
component. No endpoint maps, splitting, or comparison outcome are supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C]
variable {S T : ShortComplex C} (n m a b : ℤ)

section Preadditive

variable [Preadditive C]

/-- Every original middle map has zero cross term between the coprime supports. -/
@[reassoc] theorem coprimeMiddle_cross_zero (β : S.X₂ ⟶ T.X₂)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 T.X₃ = 0)
    (hbez : a * n + b * m = 1) : (S.f ≫ β) ≫ T.g = 0 :=
  hom_eq_zero_of_coprime_scalar_supports n m a b ((S.f ≫ β) ≫ T.g) hn hm hbez

end Preadditive

section Abelian

variable [Abelian C] (hS : S.ShortExact) (hT : T.ShortExact)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 T.X₃ = 0)

include hS hT hn hm in
/-- Native exactness extends an arbitrary original middle map to a full row map. -/
def coprimeMiddleRowHom (hbez : a * n + b * m = 1) (β : S.X₂ ⟶ T.X₂) : S ⟶ T where
  τ₁ := by
    letI := hT.mono_f
    exact hT.exact.lift (S.f ≫ β)
      (by exact coprimeMiddle_cross_zero n m a b β hn hm hbez)
  τ₂ := β
  τ₃ := by
    letI := hS.epi_g
    exact hS.exact.desc (β ≫ T.g)
      (by simpa only [Category.assoc] using coprimeMiddle_cross_zero n m a b β hn hm hbez)
  comm₁₂ := by
    letI := hT.mono_f
    exact hT.exact.lift_f _ _
  comm₂₃ := by
    letI := hS.epi_g
    exact (hS.exact.g_desc _ _).symm

/-- The extended row map keeps the given middle component exactly. -/
@[simp] theorem coprimeMiddleRowHom_τ₂ (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) :
    (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).τ₂ = β := rfl

/-- The first component is characterized by the original first inclusion. -/
@[reassoc] theorem coprimeMiddleRowHom_τ₁_f (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) :
    (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).τ₁ ≫ T.f = S.f ≫ β :=
  (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).comm₁₂

/-- The third component is characterized by the original third projection. -/
@[reassoc] theorem coprimeMiddleRowHom_g_τ₃ (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) :
    S.g ≫ (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).τ₃ = β ≫ T.g :=
  (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).comm₂₃.symm

/-- Actual monicity and epicity identify every row map with the prescribed middle map. -/
theorem coprimeMiddleRowHom_unique (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) (φ : S ⟶ T) (hβ : φ.τ₂ = β) :
    φ = coprimeMiddleRowHom n m a b hS hT hn hm hbez β := by
  letI := hT.mono_f
  letI := hS.epi_g
  apply ShortComplex.hom_ext
  · apply (cancel_mono T.f).1
    calc
      φ.τ₁ ≫ T.f = S.f ≫ φ.τ₂ := φ.comm₁₂
      _ = S.f ≫ β := by rw [hβ]
      _ = (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).τ₁ ≫ T.f :=
        (coprimeMiddleRowHom_τ₁_f n m a b hS hT hn hm hbez β).symm
  · exact hβ
  · apply (cancel_epi S.g).1
    calc
      S.g ≫ φ.τ₃ = φ.τ₂ ≫ T.g := φ.comm₂₃.symm
      _ = β ≫ T.g := by rw [hβ]
      _ = S.g ≫ (coprimeMiddleRowHom n m a b hS hT hn hm hbez β).τ₃ :=
        (coprimeMiddleRowHom_g_τ₃ n m a b hS hT hn hm hbez β).symm

/-- Every original middle map admits exactly one full row map. -/
theorem coprimeMiddleRowHom_existsUnique (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) : ∃! φ : S ⟶ T, φ.τ₂ = β := by
  refine ⟨coprimeMiddleRowHom n m a b hS hT hn hm hbez β, rfl, ?_⟩
  intro φ hφ
  exact coprimeMiddleRowHom_unique n m a b hS hT hn hm hbez β φ hφ

end Abelian

end CategoryTheory.ShortComplex

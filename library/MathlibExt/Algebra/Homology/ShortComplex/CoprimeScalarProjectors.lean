/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarSplitting

/-!
# Central complementary projectors from coprime scalar supports

The computed first and third summand projectors of an actual short exact row
are the original integer scalars b*m and a*n on its middle term. They are
complementary orthogonal idempotents and commute with every original middle
map between rows with the same coprime supports.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) (hS : S.ShortExact) (n m a b : ℤ)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)

include hS hn hm in
/-- The first original summand projector is the computed retraction followed by inclusion. -/
def coprimeScalarFirstProjector (hbez : a * n + b * m = 1) : S.X₂ ⟶ S.X₂ :=
  (coprimeScalarSplitting S hS n m a b hn hm hbez).r ≫ S.f

include hS hn hm in
/-- The third original summand projector is the projection followed by computed section. -/
def coprimeScalarThirdProjector (hbez : a * n + b * m = 1) : S.X₂ ⟶ S.X₂ :=
  S.g ≫ (coprimeScalarSplitting S hS n m a b hn hm hbez).s

/-- The first actual summand projector is the original scalar b*m. -/
theorem coprimeScalarFirstProjector_scalar (hbez : a * n + b * m = 1) :
    coprimeScalarFirstProjector S hS n m a b hn hm hbez = (b * m) • 𝟙 S.X₂ := by
  simp only [coprimeScalarFirstProjector, coprimeScalarSplitting_r,
    Preadditive.zsmul_comp, coprimeScalarRetractionBase_f, mul_smul]

/-- The third actual summand projector is the original scalar a*n. -/
theorem coprimeScalarThirdProjector_scalar (hbez : a * n + b * m = 1) :
    coprimeScalarThirdProjector S hS n m a b hn hm hbez = (a * n) • 𝟙 S.X₂ := by
  simp only [coprimeScalarThirdProjector, coprimeScalarSplitting_s,
    Preadditive.comp_zsmul, coprimeScalarSectionBase_g, mul_smul]

/-- The two actual original summand projectors sum to the identity. -/
theorem coprimeScalarProjectors_add (hbez : a * n + b * m = 1) :
    coprimeScalarFirstProjector S hS n m a b hn hm hbez +
      coprimeScalarThirdProjector S hS n m a b hn hm hbez = 𝟙 S.X₂ :=
  (coprimeScalarSplitting S hS n m a b hn hm hbez).id

/-- The first actual summand projector is idempotent. -/
@[reassoc] theorem coprimeScalarFirstProjector_idempotent (hbez : a * n + b * m = 1) :
    coprimeScalarFirstProjector S hS n m a b hn hm hbez ≫
      coprimeScalarFirstProjector S hS n m a b hn hm hbez =
        coprimeScalarFirstProjector S hS n m a b hn hm hbez := by
  let σ := coprimeScalarSplitting S hS n m a b hn hm hbez
  change (σ.r ≫ S.f) ≫ (σ.r ≫ S.f) = σ.r ≫ S.f
  calc
    _ = σ.r ≫ ((S.f ≫ σ.r) ≫ S.f) := by simp only [Category.assoc]
    _ = σ.r ≫ S.f := by rw [σ.f_r, Category.id_comp]

/-- The third actual summand projector is idempotent. -/
@[reassoc] theorem coprimeScalarThirdProjector_idempotent (hbez : a * n + b * m = 1) :
    coprimeScalarThirdProjector S hS n m a b hn hm hbez ≫
      coprimeScalarThirdProjector S hS n m a b hn hm hbez =
        coprimeScalarThirdProjector S hS n m a b hn hm hbez := by
  let σ := coprimeScalarSplitting S hS n m a b hn hm hbez
  change (S.g ≫ σ.s) ≫ (S.g ≫ σ.s) = S.g ≫ σ.s
  calc
    _ = S.g ≫ ((σ.s ≫ S.g) ≫ σ.s) := by simp only [Category.assoc]
    _ = S.g ≫ σ.s := by rw [σ.s_g, Category.id_comp]

/-- First then third projection is zero on the actual middle object. -/
@[reassoc] theorem coprimeScalarFirstProjector_third (hbez : a * n + b * m = 1) :
    coprimeScalarFirstProjector S hS n m a b hn hm hbez ≫
      coprimeScalarThirdProjector S hS n m a b hn hm hbez = 0 := by
  let σ := coprimeScalarSplitting S hS n m a b hn hm hbez
  change (σ.r ≫ S.f) ≫ (S.g ≫ σ.s) = 0
  calc
    _ = σ.r ≫ ((S.f ≫ S.g) ≫ σ.s) := by simp only [Category.assoc]
    _ = 0 := by rw [S.zero, Limits.zero_comp, Limits.comp_zero]

/-- Third then first projection is zero on the actual middle object. -/
@[reassoc] theorem coprimeScalarThirdProjector_first (hbez : a * n + b * m = 1) :
    coprimeScalarThirdProjector S hS n m a b hn hm hbez ≫
      coprimeScalarFirstProjector S hS n m a b hn hm hbez = 0 := by
  let σ := coprimeScalarSplitting S hS n m a b hn hm hbez
  change (S.g ≫ σ.s) ≫ (σ.r ≫ S.f) = 0
  calc
    _ = S.g ≫ ((σ.s ≫ σ.r) ≫ S.f) := by simp only [Category.assoc]
    _ = 0 := by rw [σ.s_r, Limits.zero_comp, Limits.comp_zero]

/-- Every original middle map commutes with the first coprime-support projector. -/
@[reassoc] theorem coprimeScalarFirstProjector_naturality
    (T : ShortComplex C) (hT : T.ShortExact)
    (hnT : n • 𝟙 T.X₁ = 0) (hmT : m • 𝟙 T.X₃ = 0)
    (hbez : a * n + b * m = 1) (β : S.X₂ ⟶ T.X₂) :
    β ≫ coprimeScalarFirstProjector T hT n m a b hnT hmT hbez =
      coprimeScalarFirstProjector S hS n m a b hn hm hbez ≫ β := by
  simp only [coprimeScalarFirstProjector_scalar, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]

/-- Every original middle map commutes with the third coprime-support projector. -/
@[reassoc] theorem coprimeScalarThirdProjector_naturality
    (T : ShortComplex C) (hT : T.ShortExact)
    (hnT : n • 𝟙 T.X₁ = 0) (hmT : m • 𝟙 T.X₃ = 0)
    (hbez : a * n + b * m = 1) (β : S.X₂ ⟶ T.X₂) :
    β ≫ coprimeScalarThirdProjector T hT n m a b hnT hmT hbez =
      coprimeScalarThirdProjector S hS n m a b hn hm hbez ≫ β := by
  simp only [coprimeScalarThirdProjector_scalar, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]

end CategoryTheory.ShortComplex

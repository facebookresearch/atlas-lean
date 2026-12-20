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
# Exact splitting from coprime scalar endpoint supports

An actual short exact row whose first and third terms have coprime integer
annihilators splits by native exactness lifts and descents. The computed section
and retraction retain the original row maps, and their sum is the identity by
the original Bezout equation. A splitting is constructed, not supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) (hS : S.ShortExact) (n m u v : ℤ)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)

include hn in
private theorem firstMap_comp_scalar : S.f ≫ (n • 𝟙 S.X₂) = 0 := by
  have h := congrArg (fun a : S.X₁ ⟶ S.X₁ => a ≫ S.f) hn
  simpa only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, Limits.zero_comp] using h

include hm in
private theorem scalar_comp_thirdMap : (m • 𝟙 S.X₂) ≫ S.g = 0 := by
  have h := congrArg (fun a : S.X₃ ⟶ S.X₃ => S.g ≫ a) hm
  simpa only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, Limits.comp_zero] using h

include hS hn in
/-- The first endpoint annihilator gives the native section base by exact cokernel descent. -/
def coprimeScalarSectionBase : S.X₃ ⟶ S.X₂ := by
  letI := hS.epi_g
  exact hS.exact.desc (n • 𝟙 S.X₂) (by exact firstMap_comp_scalar S n hn)

include hS hm in
/-- The third endpoint annihilator gives the native retraction base by exact kernel lifting. -/
def coprimeScalarRetractionBase : S.X₂ ⟶ S.X₁ := by
  letI := hS.mono_f
  exact hS.exact.lift (m • 𝟙 S.X₂) (by exact scalar_comp_thirdMap S m hm)

/-- The section base retains its original quotient projection characteristic. -/
@[reassoc] theorem coprimeScalarSectionBase_g :
    S.g ≫ coprimeScalarSectionBase S hS n hn = n • 𝟙 S.X₂ := by
  letI := hS.epi_g
  exact hS.exact.g_desc _ _

/-- The retraction base retains its original kernel inclusion characteristic. -/
@[reassoc] theorem coprimeScalarRetractionBase_f :
    coprimeScalarRetractionBase S hS m hm ≫ S.f = m • 𝟙 S.X₂ := by
  letI := hS.mono_f
  exact hS.exact.lift_f _ _

/-- The section base acts by its original scalar on the third endpoint. -/
@[reassoc] theorem coprimeScalarSectionBase_g_right :
    coprimeScalarSectionBase S hS n hn ≫ S.g = n • 𝟙 S.X₃ := by
  letI := hS.epi_g
  apply (cancel_epi S.g).1
  rw [← Category.assoc, coprimeScalarSectionBase_g]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- The retraction base acts by its original scalar on the first endpoint. -/
@[reassoc] theorem coprimeScalarRetractionBase_f_left :
    S.f ≫ coprimeScalarRetractionBase S hS m hm = m • 𝟙 S.X₁ := by
  letI := hS.mono_f
  apply (cancel_mono S.f).1
  rw [Category.assoc, coprimeScalarRetractionBase_f]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

include hS hn hm in
/-- The original Bezout identity constructs a splitting of the actual short exact row. -/
def coprimeScalarSplitting (hbez : u * n + v * m = 1) : S.Splitting where
  r := v • coprimeScalarRetractionBase S hS m hm
  s := u • coprimeScalarSectionBase S hS n hn
  f_r := by
    have h := congrArg (fun a : ℤ => a • 𝟙 S.X₁) hbez
    simpa only [Preadditive.comp_zsmul, coprimeScalarRetractionBase_f_left,
      add_zsmul, mul_smul, hn, smul_zero, zero_add, one_zsmul] using h
  s_g := by
    have h := congrArg (fun a : ℤ => a • 𝟙 S.X₃) hbez
    simpa only [Preadditive.zsmul_comp, coprimeScalarSectionBase_g_right,
      add_zsmul, mul_smul, hm, smul_zero, add_zero, one_zsmul] using h
  id := by
    calc
      _ = (v * m) • 𝟙 S.X₂ + (u * n) • 𝟙 S.X₂ := by
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          coprimeScalarRetractionBase_f, coprimeScalarSectionBase_g, mul_smul]
      _ = (u * n) • 𝟙 S.X₂ + (v * m) • 𝟙 S.X₂ := add_comm _ _
      _ = (u * n + v * m) • 𝟙 S.X₂ := (add_zsmul _ _ _).symm
      _ = 𝟙 S.X₂ := by rw [hbez, one_zsmul]

/-- The computed splitting's section retains the original exact cokernel descent. -/
theorem coprimeScalarSplitting_s (hbez : u * n + v * m = 1) :
    (coprimeScalarSplitting S hS n m u v hn hm hbez).s =
      u • coprimeScalarSectionBase S hS n hn := rfl

/-- The computed splitting's retraction retains the original exact kernel lift. -/
theorem coprimeScalarSplitting_r (hbez : u * n + v * m = 1) :
    (coprimeScalarSplitting S hS n m u v hn hm hbez).r =
      v • coprimeScalarRetractionBase S hS m hm := rfl

end CategoryTheory.ShortComplex

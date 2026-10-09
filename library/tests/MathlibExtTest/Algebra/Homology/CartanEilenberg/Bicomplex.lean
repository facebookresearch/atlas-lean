/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.Bicomplex
public import MathlibExt.Algebra.Homology.CartanEilenberg.Existence

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L : ChainComplex C ℕ} (P : CartanEilenbergResolution L)

example (j : ℕ) :
    (P.termResolution (j + 1)).complex ⟶
      (P.termResolution j).complex :=
  P.termDifferential j

example (j : ℕ) :
    P.termDifferential j =
      (P.termHorseshoe (j + 1)).p ≫
        (P.cyclesHorseshoe j).i ≫
        (P.termHorseshoe j).i :=
  P.termDifferential_eq j

example (j : ℕ) :
    P.termDifferential (j + 1) ≫ P.termDifferential j = 0 :=
  P.termDifferential_comp j

example (j : ℕ) :
    P.termDifferential j ≫ (P.termResolution j).π =
      (P.termResolution (j + 1)).π ≫
        (ChainComplex.single₀ C).map (L.d (j + 1) j) :=
  P.termDifferential_comp_π j

example (j : ℕ) :
    ProjectiveResolution.Hom
      (P.termResolution (j + 1)) (P.termResolution j)
      (L.d (j + 1) j) :=
  P.termDifferentialHom j

example (j : ℕ) :
    (P.termDifferentialHom j).hom = P.termDifferential j := by
  simp

example : ChainComplex (ChainComplex C ℕ) ℕ :=
  P.termComplex

example (j : ℕ) :
    P.termComplex.X j = (P.termResolution j).complex := by
  simp

example (j : ℕ) :
    P.termComplex.d (j + 1) j = P.termDifferential j := by
  simp

example :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  P.bicomplex

example (a j : ℕ) :
    (P.bicomplex.X a).X j =
      (P.termResolution j).complex.X a := by
  simp

example (a j : ℕ) :
    (P.bicomplex.d (a + 1) a).f j =
      (P.termResolution j).complex.d (a + 1) a := by
  simp

example (a j : ℕ) :
    (P.bicomplex.X a).d (j + 1) j =
      (P.termDifferential j).f a := by
  simp

example (a j : ℕ) :
    Projective ((P.bicomplex.X a).X j) :=
  P.bicomplex_projective a j

example :
    P.termDifferential 1 ≫ P.termDifferential 0 = 0 := by
  simpa using P.termDifferential_comp 0

example :
    (P.bicomplex.X 0).X 0 =
      (P.termResolution 0).complex.X 0 := by
  simp

section Chosen

variable [HasProjectiveResolutions C]

example :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (CartanEilenbergResolution.of L).bicomplex

example (a j : ℕ) :
    Projective
      (((CartanEilenbergResolution.of L).bicomplex.X a).X j) := by
  exact (CartanEilenbergResolution.of L).bicomplex_projective a j

end Chosen

end HomologicalComplex

end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingCoefficientChange

/-!
# Naturality and composition of section defects

Natural transformations between additive functors commute with the
section-defect coordinate. The equations remain compatible with
composition of short-complex morphisms and natural transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {H K L : C ⥤ D} [H.Additive] [K.Additive] [L.Additive]
  {S T U : ShortComplex C}

/-- A natural transformation between additive functors commutes with the defect coordinate of a
morphism. -/
theorem sourceDefect_natTrans_square
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) (a : H ⟶ K) :
    sourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) ≫ a.app T.X₁ =
      a.app S.X₃ ≫ sourceDefect (s.map K) (t.map K) (K.mapShortComplex.map f) := by
  rw [← map_sourceDefect, ← map_sourceDefect]
  exact a.naturality (sourceDefect s t f)

/-- Two natural transformations commute in order with a section-defect coordinate. -/
theorem sourceDefect_natTrans_comp
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) (a : H ⟶ K) (b : K ⟶ L) :
    sourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) ≫
        a.app T.X₁ ≫ b.app T.X₁ =
      a.app S.X₃ ≫ b.app S.X₃ ≫
        sourceDefect (s.map L) (t.map L) (L.mapShortComplex.map f) := by
  rw [← Category.assoc, sourceDefect_natTrans_square, Category.assoc,
    sourceDefect_natTrans_square, ← Category.assoc]

/-- An additive-functor natural transformation preserves the ordered defect sum for a composite. -/
theorem sourceDefect_comp_natTrans
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) (a : H ⟶ K) :
    (H.map (sourceDefect s t f) ≫ H.map g.τ₁ +
      H.map f.τ₃ ≫ H.map (sourceDefect t u g)) ≫ a.app U.X₁ =
      a.app S.X₃ ≫ (K.map (sourceDefect s t f) ≫ K.map g.τ₁ +
        K.map f.τ₃ ≫ K.map (sourceDefect t u g)) := by
  rw [← map_sourceDefect_comp, ← map_sourceDefect_comp]
  exact a.naturality (sourceDefect s u (f ≫ g))


end CategoryTheory.ShortComplex.Splitting

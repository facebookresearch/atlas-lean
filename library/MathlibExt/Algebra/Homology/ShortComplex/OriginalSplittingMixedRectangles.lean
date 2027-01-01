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

Natural transformations commute with the section-defect coordinate of
splittings mapped along additive functors (`Splitting.map` requires
additivity). The equations remain compatible with composition of
short-complex morphisms and natural transformations: the two-step
equation needs no additivity of the middle functor, and the ordered
defect sum for a composite is preserved by a natural transformation
between arbitrary functors.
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

omit [K.Additive] in
/-- Two natural transformations commute in order with a section-defect coordinate. Only the outer
functors `H` and `L` need to be additive (for `s.map H` and `s.map L`); the middle functor `K` is
arbitrary. -/
theorem sourceDefect_natTrans_comp
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) (a : H ⟶ K) (b : K ⟶ L) :
    sourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) ≫
        a.app T.X₁ ≫ b.app T.X₁ =
      a.app S.X₃ ≫ b.app S.X₃ ≫
        sourceDefect (s.map L) (t.map L) (L.mapShortComplex.map f) := by
  rw [← map_sourceDefect, ← map_sourceDefect, ← Category.assoc, a.naturality,
    Category.assoc, b.naturality]

omit [H.Additive] [K.Additive] in
/-- A natural transformation between arbitrary functors preserves the ordered defect sum for a
composite. The case of additive functors is a special case. -/
theorem sourceDefect_comp_natTrans
    (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)
    (f : S ⟶ T) (g : T ⟶ U) (a : H ⟶ K) :
    (H.map (sourceDefect s t f) ≫ H.map g.τ₁ +
      H.map f.τ₃ ≫ H.map (sourceDefect t u g)) ≫ a.app U.X₁ =
      a.app S.X₃ ≫ (K.map (sourceDefect s t f) ≫ K.map g.τ₁ +
        K.map f.τ₃ ≫ K.map (sourceDefect t u g)) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, ← Functor.map_comp,
    NatTrans.naturality]


end CategoryTheory.ShortComplex.Splitting

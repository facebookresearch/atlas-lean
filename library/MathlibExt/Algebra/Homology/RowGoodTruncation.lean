/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Whiskering

/-!
# Functorial good truncation of the original horizontal rows

The native cochain truncation is transported to opposite chain complexes.
Mapping the resolution complex and flipping back retains the original
horizontal/resolution index ordering. Its natural inclusion dualizes to
the cochain total projection. Lower and negative-resolution support are
proved for the resulting bicomplex from the original support conditions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private instance cochainGoodTruncGE_additive (n : ℤ) :
    ((ComplexShape.embeddingUpIntGE n).truncGEFunctor C).Additive where
  map_add {X Y} {f g} := by
    apply (cancel_epi (X.πTruncGE (ComplexShape.embeddingUpIntGE n))).1
    change X.πTruncGE (ComplexShape.embeddingUpIntGE n) ≫
        HomologicalComplex.truncGEMap (f + g) (ComplexShape.embeddingUpIntGE n) =
      X.πTruncGE (ComplexShape.embeddingUpIntGE n) ≫
        (HomologicalComplex.truncGEMap f (ComplexShape.embeddingUpIntGE n) +
          HomologicalComplex.truncGEMap g (ComplexShape.embeddingUpIntGE n))
    rw [HomologicalComplex.πTruncGE_naturality, Preadditive.comp_add,
      HomologicalComplex.πTruncGE_naturality, HomologicalComplex.πTruncGE_naturality,
      Preadditive.add_comp]

/-- The existing good cochain truncation, transported to the original opposite chain rows. -/
def rowGoodTruncGEFunctor (n : ℤ) : ChainComplex Cᵒᵖ ℤ ⥤ ChainComplex Cᵒᵖ ℤ :=
  (((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).rightOp :
      ChainComplex Cᵒᵖ ℤ ⥤ (CochainComplex C ℤ)ᵒᵖ) ⋙
    (((ComplexShape.embeddingUpIntGE n).truncGEFunctor C).op :
      (CochainComplex C ℤ)ᵒᵖ ⥤ (CochainComplex C ℤ)ᵒᵖ)) ⋙
      (HomologicalComplex.opFunctor C (ComplexShape.up ℤ) :
        (CochainComplex C ℤ)ᵒᵖ ⥤ ChainComplex Cᵒᵖ ℤ)

/-- Rowwise good truncation preserves addition of chain maps. -/
instance rowGoodTruncGEFunctor_additive (n : ℤ) : (rowGoodTruncGEFunctor (C := C) n).Additive := by
  letI : (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).Additive :=
    { map_add := by
        intro X Y f g
        apply HomologicalComplex.hom_ext
        intro i
        rfl }
  let U : ChainComplex Cᵒᵖ ℤ ⥤ (CochainComplex C ℤ)ᵒᵖ :=
    (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).rightOp
  let T : (CochainComplex C ℤ)ᵒᵖ ⥤ (CochainComplex C ℤ)ᵒᵖ :=
    ((ComplexShape.embeddingUpIntGE n).truncGEFunctor C).op
  let O : (CochainComplex C ℤ)ᵒᵖ ⥤ ChainComplex Cᵒᵖ ℤ :=
    HomologicalComplex.opFunctor C (ComplexShape.up ℤ)
  letI : U.Additive :=
    Functor.rightOp_additive (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ))
  letI : ((ComplexShape.embeddingUpIntGE n).truncGEFunctor C).Additive :=
    cochainGoodTruncGE_additive (C := C) n
  letI : T.Additive :=
    Functor.op_additive ((ComplexShape.embeddingUpIntGE n).truncGEFunctor C)
  letI : O.Additive :=
    { map_add := by
        intro X Y f g
        apply HomologicalComplex.hom_ext
        intro i
        rfl }
  change ((U ⋙ T) ⋙ O).Additive
  refine { map_add := ?_ }
  intro X Y f g
  change O.map (T.map (U.map (f + g))) =
    O.map (T.map (U.map f)) + O.map (T.map (U.map g))
  erw [U.map_add, T.map_add, O.map_add]

/-- The transported native projection is a natural inclusion in the original opposite rows. -/
def rowGoodTruncGEInclusion (n : ℤ) : rowGoodTruncGEFunctor (C := C) n ⟶ 𝟭 _ := by
  let U := (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).rightOp
  let O := HomologicalComplex.opFunctor C (ComplexShape.up ℤ)
  let π := (ComplexShape.embeddingUpIntGE n).πTruncGENatTrans C
  let e : (U ⋙ (𝟭 (CochainComplex C ℤ)).op) ⋙ O ≅ 𝟭 (ChainComplex Cᵒᵖ ℤ) := Iso.refl _
  exact Functor.whiskerRight (Functor.whiskerLeft U (NatTrans.op π)) O ≫ e.hom

variable (B : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))

/-- Truncate the horizontal rows and flip back before totalization. -/
def rowGoodTruncGEBicomplex (n : ℤ) :
    HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip
    (((rowGoodTruncGEFunctor (C := C) n).mapHomologicalComplex (ComplexShape.down ℤ)).obj
      B.flip)

/-- The bare truncated bicomplex maps naturally to the original bicomplex. -/
def rowGoodTruncGEBicomplexInclusion (n : ℤ) : rowGoodTruncGEBicomplex B n ⟶ B := by
  let h := ((rowGoodTruncGEInclusion (C := C) n).mapHomologicalComplex
    (ComplexShape.down ℤ)).app B.flip
  let e := (Functor.mapHomologicalComplexIdIso (ChainComplex Cᵒᵖ ℤ)
    (ComplexShape.down ℤ)).app B.flip
  exact (HomologicalComplex₂.flipFunctor Cᵒᵖ (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)).map (h ≫ e.hom)

/-- Good horizontal truncation supplies its own original-degree lower support. -/
lemma rowGoodTruncGEBicomplex_zero_below (n p r : ℤ) (hp : p < n) :
    IsZero (((rowGoodTruncGEBicomplex B n).X p).X r) := by
  let R : CochainComplex C ℤ := (B.flip.X r).unop
  change IsZero (Opposite.op ((CochainComplex.truncGE R n).X p))
  exact (CochainComplex.isZero_of_isStrictlyGE
    (CochainComplex.truncGE R n) n p hp).op

/-- The original negative-resolution support is preserved by functorial row truncation. -/
lemma rowGoodTruncGEBicomplex_zero_negative
    (hB : ∀ p r : ℤ, r < 0 → IsZero ((B.X p).X r)) (n p r : ℤ) (hr : r < 0) :
    IsZero (((rowGoodTruncGEBicomplex B n).X p).X r) := by
  have hrow : IsZero (B.flip.X r) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro j
    exact (hB j r hr).eq_of_src _ _
  have ht := Functor.map_isZero (rowGoodTruncGEFunctor (C := C) n) hrow
  exact Functor.map_isZero (HomologicalComplex.eval Cᵒᵖ (ComplexShape.down ℤ) p) ht

/-- Any original horizontal lower support is retained by the native good truncation. -/
lemma rowGoodTruncGEBicomplex_zero_below_of_bound
    (a : ℤ) (hB : ∀ p r : ℤ, p < a → IsZero ((B.X p).X r))
    (n p r : ℤ) (hp : p < a) : IsZero (((rowGoodTruncGEBicomplex B n).X p).X r) := by
  let R : CochainComplex C ℤ := (B.flip.X r).unop
  have hR : IsZero (R.X p) := (hB p r hp).unop
  have h : IsZero ((CochainComplex.truncGE R n).X p) :=
    IsZero.of_epi
      ((HomologicalComplex.πTruncGE R (ComplexShape.embeddingUpIntGE n)).f p) hR
  exact h.op

end HomologicalComplex₂

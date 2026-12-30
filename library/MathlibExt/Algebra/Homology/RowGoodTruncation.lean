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
proved for the resulting bare bicomplex, without a CE normalization record.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private instance cochainGoodTruncGE_additive (n : ℤ) :
    ((ComplexShape.embeddingUpIntGE n).truncGEFunctor C).Additive where
  map_add {X Y f g} := by
    let e := ComplexShape.embeddingUpIntGE n
    let T := e.truncGEFunctor C
    let πX : X ⟶ T.obj X := HomologicalComplex.πTruncGE X e
    let πY : Y ⟶ T.obj Y := HomologicalComplex.πTruncGE Y e
    letI : Epi πX := inferInstanceAs (Epi (HomologicalComplex.πTruncGE X e))
    have h (k : X ⟶ Y) : πX ≫ T.map k = k ≫ πY :=
      HomologicalComplex.πTruncGE_naturality k e
    apply (cancel_epi πX).1
    change πX ≫ T.map (f + g) = πX ≫ (T.map f + T.map g)
    have hadd : (f + g) ≫ πY = f ≫ πY + g ≫ πY :=
      Preadditive.add_comp X Y (T.obj Y) f g πY
    have hcomp : πX ≫ (T.map f + T.map g) = πX ≫ T.map f + πX ≫ T.map g :=
      Preadditive.comp_add X (T.obj X) (T.obj Y) πX (T.map f) (T.map g)
    have hsum : f ≫ πY + g ≫ πY = πX ≫ T.map f + πX ≫ T.map g :=
      congrArg₂ (fun s t : X ⟶ T.obj Y => s + t) (h f).symm (h g).symm
    exact (h (f + g)).trans (hadd.trans (hsum.trans hcomp.symm))

/-- The existing good cochain truncation, transported to the original opposite chain rows. -/
def rowGoodTruncGEFunctor (n : ℤ) : ChainComplex Cᵒᵖ ℤ ⥤ ChainComplex Cᵒᵖ ℤ :=
  ((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).rightOp ⋙
    ((ComplexShape.embeddingUpIntGE n).truncGEFunctor C).op) ⋙
      HomologicalComplex.opFunctor C (ComplexShape.up ℤ)

/-- Rowwise good truncation preserves addition of chain maps. -/
instance rowGoodTruncGEFunctor_additive (n : ℤ) : (rowGoodTruncGEFunctor (C := C) n).Additive := by
  let U₀ : (ChainComplex Cᵒᵖ ℤ)ᵒᵖ ⥤ CochainComplex C ℤ :=
    HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)
  let U : ChainComplex Cᵒᵖ ℤ ⥤ (CochainComplex C ℤ)ᵒᵖ := U₀.rightOp
  let T : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
    (ComplexShape.embeddingUpIntGE n).truncGEFunctor C
  let O : (CochainComplex C ℤ)ᵒᵖ ⥤ ChainComplex Cᵒᵖ ℤ :=
    HomologicalComplex.opFunctor C (ComplexShape.up ℤ)
  letI : U₀.Additive := inferInstanceAs
    ((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).Additive)
  letI : U.Additive := Functor.rightOp_additive U₀
  letI : T.Additive := cochainGoodTruncGE_additive (C := C) n
  letI : (T.op).Additive := Functor.op_additive T
  letI : O.Additive := inferInstanceAs
    ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).Additive)
  constructor
  intro X Y f g
  change O.map (T.op.map (U.map (f + g))) =
    O.map (T.op.map (U.map f)) + O.map (T.op.map (U.map g))
  rw [Functor.map_add U, Functor.map_add T.op, Functor.map_add O]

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
  let flip := HomologicalComplex₂.flipFunctor Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  let T := (rowGoodTruncGEFunctor (C := C) n).mapHomologicalComplex (ComplexShape.down ℤ)
  flip.obj (T.obj (flip.obj B))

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
  let R : CochainComplex C ℤ := ((HomologicalComplex₂.flip B).X r).unop
  let T := CochainComplex.truncGE R n
  change IsZero (Opposite.op (T.X p))
  have hz : IsZero (T.X p) := CochainComplex.isZero_of_isStrictlyGE
    (CochainComplex.truncGE R n) n p hp
  exact hz.op

/-- The original negative-resolution support is preserved by functorial row truncation. -/
lemma rowGoodTruncGEBicomplex_zero_negative
    (hB : ∀ p r : ℤ, r < 0 → IsZero ((B.X p).X r)) (n p r : ℤ) (hr : r < 0) :
    IsZero (((rowGoodTruncGEBicomplex B n).X p).X r) := by
  let R : ChainComplex Cᵒᵖ ℤ := (HomologicalComplex₂.flip B).X r
  have hrow : IsZero R := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.hom_ext
    intro j
    exact (hB j r hr).eq_of_src _ _
  let F := rowGoodTruncGEFunctor (C := C) n
  have ht : IsZero (F.obj R) := Functor.map_isZero F hrow
  change IsZero ((F.obj R).X p)
  exact Functor.map_isZero (HomologicalComplex.eval Cᵒᵖ (ComplexShape.down ℤ) p) ht

/-- Any original horizontal lower support is retained by the native good truncation. -/
lemma rowGoodTruncGEBicomplex_zero_below_of_bound
    (a : ℤ) (hB : ∀ p r : ℤ, p < a → IsZero ((B.X p).X r))
    (n p r : ℤ) (hp : p < a) : IsZero (((rowGoodTruncGEBicomplex B n).X p).X r) := by
  let R : CochainComplex C ℤ := ((HomologicalComplex₂.flip B).X r).unop
  let e := ComplexShape.embeddingUpIntGE n
  let T := CochainComplex.truncGE R n
  let π : R ⟶ T := HomologicalComplex.πTruncGE R e
  letI : Epi (π.f p) := inferInstanceAs
    (Epi ((HomologicalComplex.πTruncGE R e).f p))
  have hR : IsZero (R.X p) := (hB p r hp).unop
  have hT : IsZero (T.X p) := IsZero.of_epi (π.f p) hR
  change IsZero (Opposite.op (T.X p))
  exact hT.op

/-- The native good-row truncation map on the supplied bicomplex morphism. -/
def rowGoodTruncGEBicomplexMap (n : ℤ)
    {K L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (f : K ⟶ L) : rowGoodTruncGEBicomplex K n ⟶ rowGoodTruncGEBicomplex L n :=
  let flip := HomologicalComplex₂.flipFunctor Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  let cut := (rowGoodTruncGEFunctor (C := C) n).mapHomologicalComplex (ComplexShape.down ℤ)
  flip.map (cut.map (flip.map f))

/-- The actual good-row inclusion is natural for the supplied bicomplex morphism. -/
@[reassoc]
lemma rowGoodTruncGEBicomplexInclusion_naturality (n : ℤ)
    {K L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (f : K ⟶ L) :
    rowGoodTruncGEBicomplexMap n f ≫ rowGoodTruncGEBicomplexInclusion L n =
      rowGoodTruncGEBicomplexInclusion K n ≫ f := by
  let flip := HomologicalComplex₂.flipFunctor Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  let cut := (rowGoodTruncGEFunctor (C := C) n).mapHomologicalComplex (ComplexShape.down ℤ)
  let incl := (rowGoodTruncGEInclusion (C := C) n).mapHomologicalComplex (ComplexShape.down ℤ)
  let e := Functor.mapHomologicalComplexIdIso (ChainComplex Cᵒᵖ ℤ) (ComplexShape.down ℤ)
  let i := incl ≫ e.hom
  have h : cut.map (flip.map f) ≫ i.app L.flip = i.app K.flip ≫ flip.map f :=
    i.naturality (flip.map f)
  have hf := congrArg (fun m => flip.map m) h
  have hflip : flip.map (flip.map f) = f := by
    apply HomologicalComplex.hom_ext
    intro j
    apply HomologicalComplex.hom_ext
    intro k
    rfl
  change flip.map (cut.map (flip.map f)) ≫ flip.map (i.app L.flip) =
    flip.map (i.app K.flip) ≫ f
  exact (flip.map_comp _ _).symm.trans
    (hf.trans ((flip.map_comp _ _).trans
      (congrArg (fun m => flip.map (i.app K.flip) ≫ m) hflip)))

end HomologicalComplex₂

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

public import MathlibExt.Algebra.Homology.MixedComplex.Evaluation
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Colimits of mixed complexes

A colimit cocone of underlying chain complexes has an induced mixed
operator. Each structural arrow intertwines the original and induced
operators. The square-zero and anticommutation laws can be checked on
these structural arrows, as can the compatibility of the colimit descents.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe v u w j

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {J : Type j} [Category.{w} J] [HasColimitsOfShape J C]
variable {F : J ⥤ MixedComplex C}

variable (c : Cocone (F ⋙ underlyingFunctor C)) (hc : IsColimit c)

/-- Precompose the degree-(n+1) maps of a cocone with the mixed operators
of the diagram to obtain a cocone over its degree-n evaluation. -/
def mixedOperatorCocone (n : ℕ) :
    Cocone ((F ⋙ underlyingFunctor C) ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n) :=
  (Cocone.precompose (Functor.whiskerLeft F (operatorTransformation (C := C) n))).obj
    ((HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)).mapCocone c)

/-- The mixed operator on the underlying colimit object. -/
def colimitOperator (n : ℕ) : c.pt.X n ⟶ c.pt.X (n + 1) :=
  (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) n) hc).desc
    (mixedOperatorCocone c n)

/-- The structural-arrow rule for the mixed operator on a colimit object. -/
@[reassoc]
theorem ι_colimitOperator (n : ℕ) (i : J) :
    (c.ι.app i).f n ≫ colimitOperator c hc n =
      (F.obj i).B n ≫ (c.ι.app i).f (n + 1) := by
  have h := (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) n) hc).fac
    (mixedOperatorCocone c n) i
  change (c.ι.app i).f n ≫ colimitOperator c hc n =
    (F.obj i).B n ≫ (c.ι.app i).f (n + 1) at h
  exact h

/-- Equip the point of an underlying colimit cocone with the induced mixed operator. -/
def colimitMixedComplex : MixedComplex C where
  underlying := c.pt
  B := colimitOperator c hc
  B_sq n := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) n) hc).hom_ext
    intro i
    change (c.ι.app i).f n ≫ colimitOperator c hc n ≫ colimitOperator c hc (n + 1) =
      (c.ι.app i).f n ≫ 0
    simp only [ι_colimitOperator_assoc, ι_colimitOperator, B_comp_B_assoc, zero_comp, comp_zero]
  B_b_zero := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) 0) hc).hom_ext
    intro i
    change (c.ι.app i).f 0 ≫ colimitOperator c hc 0 ≫ c.pt.d 1 0 = (c.ι.app i).f 0 ≫ 0
    let g : (F.obj i).underlying ⟶ c.pt := c.ι.app i
    have hcomm : (c.ι.app i).f 1 ≫ c.pt.d 1 0 =
        (F.obj i).underlying.d 1 0 ≫ (c.ι.app i).f 0 := by
      change g.f 1 ≫ c.pt.d 1 0 = (F.obj i).underlying.d 1 0 ≫ g.f 0
      exact HomologicalComplex.Hom.comm g 1 0
    rw [ι_colimitOperator_assoc, hcomm, B_zero_comp_d_assoc, zero_comp, comp_zero]
  anticomm n := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) (n + 1)) hc).hom_ext
    intro i
    change (c.ι.app i).f (n + 1) ≫
      (colimitOperator c hc (n + 1) ≫ c.pt.d (n + 2) (n + 1) +
        c.pt.d (n + 1) n ≫ colimitOperator c hc n) = (c.ι.app i).f (n + 1) ≫ 0
    let g : (F.obj i).underlying ⟶ c.pt := c.ι.app i
    have hcomm :
        (c.ι.app i).f (n + 2) ≫ c.pt.d (n + 2) (n + 1) =
          (F.obj i).underlying.d (n + 2) (n + 1) ≫ (c.ι.app i).f (n + 1) := by
      change g.f (n + 2) ≫ c.pt.d (n + 2) (n + 1) =
        (F.obj i).underlying.d (n + 2) (n + 1) ≫ g.f (n + 1)
      exact HomologicalComplex.Hom.comm g (n + 2) (n + 1)
    have hcommB :
        (c.ι.app i).f (n + 1) ≫ c.pt.d (n + 1) n ≫ colimitOperator c hc n =
          (F.obj i).underlying.d (n + 1) n ≫ (c.ι.app i).f n ≫ colimitOperator c hc n := by
      change g.f (n + 1) ≫ c.pt.d (n + 1) n ≫ colimitOperator c hc n =
        (F.obj i).underlying.d (n + 1) n ≫ g.f n ≫ colimitOperator c hc n
      exact HomologicalComplex.Hom.comm_assoc g (n + 1) n (colimitOperator c hc n)
    calc
      _ = ((F.obj i).B (n + 1) ≫ (F.obj i).underlying.d (n + 2) (n + 1) +
            (F.obj i).underlying.d (n + 1) n ≫ (F.obj i).B n) ≫
              (c.ι.app i).f (n + 1) := by
        simp only [comp_add, add_comp, Category.assoc, ι_colimitOperator_assoc, hcomm, hcommB,
          ι_colimitOperator]
      _ = _ := by rw [B_comp_d_add_d_comp_B, zero_comp, comp_zero]

/-- Lift a colimit cocone of underlying chain complexes to a cocone of mixed complexes. -/
def liftedColimitCocone : Cocone F where
  pt := colimitMixedComplex c hc
  ι :=
    { app := fun i =>
        { underlying := c.ι.app i
          comm_B' := fun n => ι_colimitOperator c hc n i }
      naturality := by
        intro i i' f
        apply hom_ext
        change (F.map f).underlying ≫ c.ι.app i' = c.ι.app i ≫ (𝟙 c.pt)
        have h := c.w f
        change (F.map f).underlying ≫ c.ι.app i' = c.ι.app i at h
        exact h.trans (Category.comp_id _).symm }

/-- The underlying cocone of the lifted mixed-complex cocone recovers the given chain cocone. -/
@[simp]
theorem underlyingFunctor_mapCocone_liftedColimitCocone :
    (underlyingFunctor C).mapCocone (liftedColimitCocone c hc) = c := by
  cases c
  rfl

/-- The mixed descent of a cocone from the constructed colimit cocone. -/
def descColimitCocone (s : Cocone F) : (liftedColimitCocone c hc).pt ⟶ s.pt := by
  change colimitMixedComplex c hc ⟶ s.pt
  let g : c.pt ⟶ s.pt.underlying := hc.desc ((underlyingFunctor C).mapCocone s)
  have hι (n : ℕ) (i : J) :
      (c.ι.app i).f n ≫ g.f n = (s.ι.app i).underlying.f n := by
    have h := hc.fac ((underlyingFunctor C).mapCocone s) i
    change c.ι.app i ≫ g = (s.ι.app i).underlying at h
    exact (HomologicalComplex.comp_f (c.ι.app i) g n).symm.trans
      (congrArg (fun f : (F.obj i).underlying ⟶ s.pt.underlying => f.f n) h)
  refine { underlying := g
           comm_B' := ?_ }
  intro n
  apply (isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℕ) n) hc).hom_ext
  intro i
  change (c.ι.app i).f n ≫ g.f n ≫ s.pt.B n =
    (c.ι.app i).f n ≫ colimitOperator c hc n ≫ g.f (n + 1)
  calc
    _ = (s.ι.app i).underlying.f n ≫ s.pt.B n := by rw [← Category.assoc, hι]
    _ = (F.obj i).B n ≫ (s.ι.app i).underlying.f (n + 1) := (s.ι.app i).comm_B n
    _ = (F.obj i).B n ≫ (c.ι.app i).f (n + 1) ≫ g.f (n + 1) := by rw [hι]
    _ = _ := (ι_colimitOperator_assoc c hc n i (g.f (n + 1))).symm

/-- The lifted cocone is a colimit cocone in mixed complexes. -/
def liftedColimitCoconeIsColimit : IsColimit (liftedColimitCocone c hc) where
  desc s := descColimitCocone c hc s
  fac s i := by
    apply hom_ext
    change c.ι.app i ≫ hc.desc ((underlyingFunctor C).mapCocone s) = (s.ι.app i).underlying
    have h := hc.fac ((underlyingFunctor C).mapCocone s) i
    change c.ι.app i ≫ hc.desc ((underlyingFunctor C).mapCocone s) = (s.ι.app i).underlying at h
    exact h
  uniq s f hf := by
    apply hom_ext
    change f.underlying = hc.desc ((underlyingFunctor C).mapCocone s)
    let g : c.pt ⟶ ((underlyingFunctor C).mapCocone s).pt := f.underlying
    apply hc.uniq ((underlyingFunctor C).mapCocone s) g
    intro i
    have h := congrArg (fun k : F.obj i ⟶ s.pt => k.underlying) (hf i)
    change c.ι.app i ≫ f.underlying = (s.ι.app i).underlying at h ⊢
    exact h

/-- Mixed complexes have colimits of any shape for which the coefficient category has colimits. -/
instance (F : J ⥤ MixedComplex C) : HasColimit F :=
  HasColimit.mk
    ⟨liftedColimitCocone (colimit.cocone (F ⋙ underlyingFunctor C)) (colimit.isColimit _),
      liftedColimitCoconeIsColimit _ _⟩

/-- Mixed complexes have colimits of shape `J` if the coefficient category does. -/
instance : HasColimitsOfShape J (MixedComplex C) := ⟨inferInstance⟩

/-- Forgetting the mixed operator preserves these colimits. -/
instance (F : J ⥤ MixedComplex C) : PreservesColimit F (underlyingFunctor C) := by
  let c := colimit.cocone (F ⋙ underlyingFunctor C)
  let h := colimit.isColimit (F ⋙ underlyingFunctor C)
  apply preservesColimit_of_preserves_colimit_cocone (liftedColimitCoconeIsColimit c h)
  rw [underlyingFunctor_mapCocone_liftedColimitCocone]
  exact h

/-- Forgetting the mixed operator preserves colimits of shape `J`. -/
instance : PreservesColimitsOfShape J (underlyingFunctor C) := ⟨inferInstance⟩

end MixedComplex

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteColimits C]

/-- Mixed complexes have finite colimits if the coefficient category does. -/
instance : HasFiniteColimits (MixedComplex C) := ⟨fun _ _ => inferInstance⟩

/-- Forgetting the mixed operator preserves finite colimits. -/
instance : PreservesFiniteColimits (underlyingFunctor C) := ⟨fun _ _ _ => inferInstance⟩

end MixedComplex

end

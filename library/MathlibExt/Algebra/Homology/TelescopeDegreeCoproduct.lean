/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialTelescopeMaps
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Tactic

/-! Evaluation of the actual telescope coproduct has a constructed degree coproduct cofan. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : ℕ → ChainComplex C ℤ) (i : ℤ)

noncomputable def telescopeDegreeExpandedCocone
    (s : Cofan (fun N : ℕ => (K N).X i)) :
    Cocone (telescopeDiagram K ⋙ HomologicalComplex.eval C (ComplexShape.down ℤ) i) where
  pt := s.pt
  ι := Discrete.natTrans (fun j => s.inj j.as)

variable [HasColimit (telescopeDiagram K)]

noncomputable def telescopeDegreeCofan : Cofan (fun N : ℕ => (K N).X i) :=
  Cofan.mk ((colimit (telescopeDiagram K)).X i)
    (fun N => (colimit.ι (telescopeDiagram K) ⟨N⟩).f i)

variable [PreservesColimit (telescopeDiagram K)
  (HomologicalComplex.eval C (ComplexShape.down ℤ) i)]

noncomputable def telescopeDegreeCofanIsColimit : IsColimit (telescopeDegreeCofan K i) := by
  let h := isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.down ℤ) i)
    (colimit.isColimit (telescopeDiagram K))
  refine Cofan.IsColimit.mk _
    (fun s => h.desc (telescopeDegreeExpandedCocone K i s)) ?_ ?_
  · intro s N
    exact h.fac (telescopeDegreeExpandedCocone K i s) ⟨N⟩
  · intro s f hf
    apply h.hom_ext
    intro j
    change (colimit.ι (telescopeDiagram K) j).f i ≫ f =
      (colimit.ι (telescopeDiagram K) j).f i ≫
        h.desc (telescopeDegreeExpandedCocone K i s)
    have hfac : (colimit.ι (telescopeDiagram K) j).f i ≫
        h.desc (telescopeDegreeExpandedCocone K i s) = s.inj j.as :=
      h.fac (telescopeDegreeExpandedCocone K i s) j
    exact (hf j.as).trans hfac.symm

lemma telescopeDegree_hasCoproduct : HasCoproduct (fun N : ℕ => (K N).X i) :=
  HasColimit.mk ⟨telescopeDegreeCofan K i, telescopeDegreeCofanIsColimit K i⟩

variable [HasCoproduct (fun N : ℕ => (K N).X i)]

omit [PreservesColimit (telescopeDiagram K)
  (HomologicalComplex.eval C (ComplexShape.down ℤ) i)] in
noncomputable def telescopeDegreeCoproductHom :
    (∐ (fun N : ℕ => (K N).X i)) ⟶ (colimit (telescopeDiagram K)).X i :=
  Sigma.desc (fun N => (colimit.ι (telescopeDiagram K) ⟨N⟩).f i)

omit [PreservesColimit (telescopeDiagram K)
  (HomologicalComplex.eval C (ComplexShape.down ℤ) i)] in
@[reassoc] lemma ι_telescopeDegreeCoproductHom (N : ℕ) :
    Sigma.ι (fun n : ℕ => (K n).X i) N ≫ telescopeDegreeCoproductHom K i =
      (colimit.ι (telescopeDiagram K) ⟨N⟩).f i := by
  exact Sigma.ι_comp_desc _ _

noncomputable def telescopeDegreeCoproductInv :
    (colimit (telescopeDiagram K)).X i ⟶ (∐ (fun N : ℕ => (K N).X i)) :=
  (telescopeDegreeCofanIsColimit K i).desc
    (Cofan.mk (∐ (fun N : ℕ => (K N).X i)) (Sigma.ι (fun N : ℕ => (K N).X i)))

@[reassoc] lemma ι_telescopeDegreeCoproductInv (N : ℕ) :
    (colimit.ι (telescopeDiagram K) ⟨N⟩).f i ≫ telescopeDegreeCoproductInv K i =
      Sigma.ι (fun n : ℕ => (K n).X i) N := by
  exact (telescopeDegreeCofanIsColimit K i).fac
    (Cofan.mk (∐ (fun N : ℕ => (K N).X i)) (Sigma.ι (fun N : ℕ => (K N).X i))) ⟨N⟩

noncomputable def telescopeDegreeCoproductIso :
    (∐ (fun N : ℕ => (K N).X i)) ≅ (colimit (telescopeDiagram K)).X i where
  hom := telescopeDegreeCoproductHom K i
  inv := telescopeDegreeCoproductInv K i
  hom_inv_id := by
    apply Sigma.hom_ext
    intro N
    let coprojection : (K N).X i ⟶ (∐ (fun n : ℕ => (K n).X i)) :=
      Sigma.ι (fun n : ℕ => (K n).X i) N
    let inclusion : (K N).X i ⟶ (colimit (telescopeDiagram K)).X i :=
      (colimit.ι (telescopeDiagram K) ⟨N⟩).f i
    let f := telescopeDegreeCoproductHom K i
    let g := telescopeDegreeCoproductInv K i
    have hHom : coprojection ≫ f = inclusion := ι_telescopeDegreeCoproductHom K i N
    have hInv : inclusion ≫ g = coprojection := ι_telescopeDegreeCoproductInv K i N
    change coprojection ≫ (f ≫ g) = coprojection ≫ 𝟙 _
    exact Eq.trans (Category.assoc coprojection f g).symm <|
      Eq.trans (congrArg (fun h => h ≫ g) hHom) <|
      Eq.trans hInv (Category.comp_id coprojection).symm
  inv_hom_id := by
    apply (telescopeDegreeCofanIsColimit K i).hom_ext
    rintro ⟨N⟩
    let coprojection : (K N).X i ⟶ (∐ (fun n : ℕ => (K n).X i)) :=
      Sigma.ι (fun n : ℕ => (K n).X i) N
    let inclusion : (K N).X i ⟶ (colimit (telescopeDiagram K)).X i :=
      (colimit.ι (telescopeDiagram K) ⟨N⟩).f i
    let f := telescopeDegreeCoproductHom K i
    let g := telescopeDegreeCoproductInv K i
    have hInv : inclusion ≫ g = coprojection := ι_telescopeDegreeCoproductInv K i N
    have hHom : coprojection ≫ f = inclusion := ι_telescopeDegreeCoproductHom K i N
    change inclusion ≫ (g ≫ f) = inclusion ≫ 𝟙 _
    exact Eq.trans (Category.assoc inclusion g f).symm <|
      Eq.trans (congrArg (fun h => h ≫ f) hInv) <|
      Eq.trans hHom (Category.comp_id inclusion).symm

end HomologicalComplex

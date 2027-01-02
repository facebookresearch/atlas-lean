/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.ColimitCriterion
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.MarkingCoverage
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Original marked subcomplex diagrams

Pull back the supplied marking to every original simplicial subcomplex.
The actual inclusions form a functor and cocone. Every native underlying
colimit of subcomplexes is the same marked colimit, and an inclusion
covers its target marks as soon as its source contains every original
mark (for instance a source containing a designated subcomplex that
holds all marks). This retains every simplex, mark and original inclusion.
-/

noncomputable section
universe u v w
open CategoryTheory Limits Opposite
open scoped Simplicial

namespace SSet.Marked

/-- Inherit the original marking on each actual simplicial subcomplex and keep the native inclusion maps. -/
def subcomplexFunctor (X : Marked.{u}) : X.toSSet.Subcomplex ⥤ Marked.{u} where
  obj S := comap X S.ι
  map f :=
    { hom := Subcomplex.toSSetFunctor.map f
      preserve {e} he := by
        exact he }
  map_id S := Hom.ext (Subcomplex.toSSetFunctor.map_id S)
  map_comp f g := Hom.ext (Subcomplex.toSSetFunctor.map_comp f g)

/-- Forgetting this actual marking recovers precisely the original subcomplex diagram. -/
@[simp]
theorem subcomplexFunctor_forget (X : Marked.{u}) :
    subcomplexFunctor X ⋙ forget = Subcomplex.toSSetFunctor := rfl

/-- The original subcomplex inclusions give the actual marked cocone into the supplied object. -/
def subcomplexCocone (X : Marked.{u}) {J : Type w} [Category.{v} J]
    (F : J ⥤ X.toSSet.Subcomplex) : Cocone (F ⋙ subcomplexFunctor X) where
  pt := X
  ι :=
    { app j := comapHom X (F.obj j).ι
      naturality j j' f := by
        apply Hom.ext
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro e
        rfl }

/-- When every original mark lies in the source subcomplex, the native marked inclusion covers all
  target marks. The case where all original marks lie in an old subcomplex contained in the source
  is a special case. -/
theorem subcomplexFunctor_map_markingSurjective (X : Marked.{u})
    {S T : X.toSSet.Subcomplex} (f : S ⟶ T)
    (hS : ∀ e : X.toSSet _⦋1⦌, e ∈ X.marking → e ∈ S.obj (op ⦋1⦌)) :
    MarkingSurjective ((subcomplexFunctor X).map f) := by
  intro e he
  let a : S.toSSet _⦋1⦌ := ⟨e.val, hS e.val he⟩
  exact ⟨a, he, by apply Subtype.ext; rfl⟩

/-- Original marked-edge coverage also retains every original vertex in that same source subcomplex. -/
theorem vertices_mem_of_marks_mem (X : Marked.{u}) (A : X.toSSet.Subcomplex)
    (hA : ∀ e : X.toSSet _⦋1⦌, e ∈ X.marking → e ∈ A.obj (op ⦋1⦌))
    (x : X.toSSet _⦋0⦌) : x ∈ A.obj (op ⦋0⦌) := by
  have h := A.map (SimplexCategory.δ (0 : Fin 2)).op (hA _ (X.degenerate_mem x))
  change X.toSSet.δ (0 : Fin 2) (X.toSSet.σ (0 : Fin 1) x) ∈ A.obj (op ⦋0⦌) at h
  exact (δ_comp_σ_self_apply (0 : Fin 1) x) ▸ h

/-- An original underlying subcomplex colimit is the same marked colimit. The underlying colimit
  already places every edge, hence every original mark, in some stage; the case where all original
  marks occur at a designated stage is a special case. -/
def subcomplexCoconeIsColimit (X : Marked.{u}) {J : Type w} [Category.{v} J]
    (F : J ⥤ X.toSSet.Subcomplex)
    (hc : IsColimit (forget.mapCocone (subcomplexCocone X F))) :
    IsColimit (subcomplexCocone X F) :=
  isColimitOfUnderlyingMarking hc (by
    intro e he
    let S : X.toSSet.Subcomplex := ⨆ j, F.obj j
    let s : Cocone ((F ⋙ subcomplexFunctor X) ⋙ forget) :=
      { pt := S.toSSet
        ι :=
          { app j := Subcomplex.homOfLE (le_iSup (fun j => F.obj j) j)
            naturality j j' f := rfl } }
    have h : hc.desc s ≫ S.ι = 𝟙 _ := hc.hom_ext fun j => by
      rw [hc.fac_assoc]
      rfl
    have hx : e ∈ S.obj (op ⦋1⦌) := by
      have h1 : S.ι.app (op ⦋1⦌) ((hc.desc s).app (op ⦋1⦌) e) = e :=
        congrArg (fun φ => φ.app (op ⦋1⦌) e) h
      exact h1 ▸ ((hc.desc s).app (op ⦋1⦌) e).2
    have hx' : e ∈ ⋃ j, (F.obj j).obj (op ⦋1⦌) := by
      simpa [S] using hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    exact ⟨j, ⟨e, hj⟩, he, rfl⟩)

end SSet.Marked

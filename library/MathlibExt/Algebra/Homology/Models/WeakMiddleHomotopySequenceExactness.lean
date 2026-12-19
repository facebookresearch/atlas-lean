/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.MiddleContractedSequenceExactness
public import MathlibExt.Algebra.Homology.Models.HomotopyModelHomologySequences

/-!
# Image-homology exactness from an original middle homotopy

The original middle contraction of a short complex of complexes may hold only
up to a supplied chain homotopy. Any additive coefficient maps that homotopy,
and native homology turns it into the actual middle identity. The native
kernel/cokernel criterion then proves exactness of the image-homology row.

A weakly compatible supplied homotopy model can carry the middle homotopy
instead. Native model sequence Isos transport its earned exactness to the
original row, without coefficient exactness or a proposed homology comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex (HomologicalComplex C c))
  (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
  (h : Homotopy (r ≫ S.f + S.g ≫ s) (𝟙 S.X₂))
  (F : C ⥤ D) [F.Additive] (i : ι)

/-- A supplied original middle chain homotopy becomes the actual middle
identity of coefficient-image homology maps. Native homotopy invariance,
additivity and homology functoriality retain both original reverse maps;
the desired homology identity is earned rather than assumed. -/
@[reassoc]
theorem weak_middle_homology_identity :
    homologyMap ((F.mapHomologicalComplex c).map r) i ≫
        homologyMap ((F.mapHomologicalComplex c).map S.f) i +
      homologyMap ((F.mapHomologicalComplex c).map S.g) i ≫
        homologyMap ((F.mapHomologicalComplex c).map s) i =
      𝟙 (((F.mapHomologicalComplex c).obj S.X₂).homology i) := by
  have hh := (F.mapHomotopy h).homologyMap_eq i
  simpa only [Functor.map_add, Functor.map_comp, homologyMap_add, homologyMap_comp,
    Functor.map_id, homologyMap_id] using hh

/-- The actual image-homology row of the original sequence is exact whenever
its middle is contracted up to an original chain homotopy. The coefficient is
merely additive and the complex shape is arbitrary; no coefficient exactness,
original-homology preservation or expected sequence Iso is a premise. -/
theorem image_homology_exact_of_weak_middle :
    (S.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact :=
  ShortComplex.NativeMiddleContraction.exact_of_middle_contraction
    (S.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i))
    (homologyMap ((F.mapHomologicalComplex c).map r) i)
    (homologyMap ((F.mapHomologicalComplex c).map s) i)
    (weak_middle_homology_identity S r s h F i)

section RetainedModel

variable (M : ShortComplex (HomologicalComplex C c))
  (e₁ : HomotopyEquiv S.X₁ M.X₁) (e₂ : HomotopyEquiv S.X₂ M.X₂)
  (e₃ : HomotopyEquiv S.X₃ M.X₃)
  (h₁₂ : Homotopy (e₁.hom ≫ M.f) (S.f ≫ e₂.hom))
  (h₂₃ : Homotopy (e₂.hom ≫ M.g) (S.g ≫ e₃.hom))

/-- A supplied retained-model middle chain homotopy suffices for exactness of
the original coefficient-image homology sequence. Native component model Isos
and the two actual weak source-map squares transport that earned exactness;
no exact image row or expected model comparison is assumed in advance. -/
theorem image_homology_exact_of_model_weak_middle
    (rM : M.X₂ ⟶ M.X₁) (sM : M.X₃ ⟶ M.X₂)
    (hM : Homotopy (rM ≫ M.f + M.g ≫ sM) (𝟙 M.X₂)) :
    (S.map (F.mapHomologicalComplex c ⋙ homologyFunctor D c i)).Exact :=
  (imageHomologySequence_exact_iff S M e₁ e₂ e₃ h₁₂ h₂₃ F i).2
    (image_homology_exact_of_weak_middle M rM sM hM F i)

end RetainedModel

end HomologicalComplex.NativeHomotopyModels

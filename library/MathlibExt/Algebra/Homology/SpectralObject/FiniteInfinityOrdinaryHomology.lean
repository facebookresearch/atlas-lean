/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FiniteFilteredComplexAbutment
public import MathlibExt.Algebra.Homology.SpectralObject.FiniteInfinityAbutment
public import MathlibExt.CategoryTheory.Filtration.FullTopColimit

/-!
# Genuine infinity grades of ordinary filtered-complex homology

For a finite monomorphic cochain diagram with zero bottom, the full
spectral interval is its top complex. Its image filtration therefore
filters the ordinary homology of that same complex. The full top gives
exhaustion by a colimit, and the finite spectral recipe gives genuine
infinity grades with their canonical quotient readers.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.SpectralSequence

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  (F : I ⥤ CochainComplex C ℤ)
  (hMono : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
  (hBottom : IsZero (F.obj (⊥ : I)))

/-- **Exhaustive ordinary homology filtration.** The inclusions of the spectral
image filtration exhibit $H^n(F_{\top})$ itself as their colimit. Its top inclusion
is the earned full-interval comparison, rather than a supplied abutment map.

Source: derived here. -/
def filteredComplexOrdinaryHomologyIsColimit (n : ℤ) :
    IsColimit (Filtration.fullTopCocone
      (filteredComplexOrdinaryHomology F hMono hBottom n).filtration) :=
  Filtration.fullTopCoconeIsColimit _

section FiniteInfinity

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {l : ℕ} (G : Fin (l + 1) ⥤ CochainComplex C ℤ)
  (hG : ∀ {i j : Fin (l + 1)} (f : i ⟶ j), Mono (G.map f))
  (hG0 : IsZero (G.obj (⊥ : Fin (l + 1))))

/-- **Genuine infinity grade on ordinary homology.** For the finite spectral recipe
of $G$, the term $E_{\infty}^{n-q,q}$ is the adjacent grade of the filtration on
the actual ordinary cohomology $H^n(G_{\top})$.

Source: derived here. -/
def finiteFilteredComplexInfinityGradeIso (n : ℤ) (q : Fin l) :
    nativeInfinityPage
        ((ofMonicComplexDiagram G hG).spectralSequence
          (SpectralObject.coreE₂CohomologicalFin l)) (n - q.val, q) ≅
      FilteredObject.gradedPiece (homOfLE (finitePage_adjacentCut q))
        (filteredComplexOrdinaryHomology G hG hG0 n) :=
  (ofMonicComplexDiagram G hG).finiteInfinityTotalDegreeGradeIso n q

/-- **Infinity quotient reader on the ordinary filtration.** The upper image at
$q+1$ maps onto $E_{\infty}^{n-q,q}$ through the original stable-page reader.

Source: derived here. -/
def finiteFilteredComplexInfinityReader (n : ℤ) (q : Fin l) :
    (filteredComplexOrdinaryHomology G hG hG0 n).filtration.obj q.succ ⟶
      nativeInfinityPage
        ((ofMonicComplexDiagram G hG).spectralSequence
          (SpectralObject.coreE₂CohomologicalFin l)) (n - q.val, q) := by
  simpa only [sub_add_cancel] using
    (ofMonicComplexDiagram G hG).finiteInfinityImageReader (n - q.val) q

/-- **Ordinary infinity reader projection.** Composing the infinity reader with
its grade comparison yields the cokernel projection of the same ordinary
homology-filtration transition.

Source: derived here. -/
@[reassoc]
theorem finiteFilteredComplexInfinityReader_grade (n : ℤ) (q : Fin l) :
    finiteFilteredComplexInfinityReader G hG hG0 n q ≫
        (finiteFilteredComplexInfinityGradeIso G hG hG0 n q).hom =
      cokernel.π ((filteredComplexOrdinaryHomology G hG hG0 n).filtration.diagram.map
        (homOfLE (finitePage_adjacentCut q))) := by
  simpa only [finiteFilteredComplexInfinityReader, finiteFilteredComplexInfinityGradeIso,
    finiteInfinityTotalDegreeGradeIso, sub_add_cancel] using
    (ofMonicComplexDiagram G hG).finiteInfinityImageReader_grade (n - q.val) q

/-- **Surjective ordinary infinity reader.** The upper ordinary-homology image
surjects onto its genuine infinity grade.

Source: derived here. -/
instance finiteFilteredComplexInfinityReader_epi (n : ℤ) (q : Fin l) :
    Epi (finiteFilteredComplexInfinityReader G hG hG0 n q) := by
  have h : finiteFilteredComplexInfinityReader G hG hG0 n q =
      cokernel.π ((filteredComplexOrdinaryHomology G hG hG0 n).filtration.diagram.map
        (homOfLE (finitePage_adjacentCut q))) ≫
          (finiteFilteredComplexInfinityGradeIso G hG hG0 n q).inv := by
    apply (cancel_mono (finiteFilteredComplexInfinityGradeIso G hG hG0 n q).hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      finiteFilteredComplexInfinityReader_grade G hG hG0 n q
  rw [h]
  infer_instance

end FiniteInfinity

end CategoryTheory.Abelian.SpectralObject

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityFiltration
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFiltration
public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor
public import MathlibExt.CategoryTheory.Filtration.LinearFullStepColimit
import Mathlib.Tactic

/-!
# Postnikov infinity and the canonical truncation-image filtration

The spectral full-interval map at an integer cut is the canonical map
obtained from the upper-truncation inclusion by right derivation and homology.
The resulting image isomorphisms identify the spectral image filtration with
the existing truncation-image filtration. Genuine infinity grades and the
integer colimit therefore use that same canonical filtration and target.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject CategoryTheory.SpectralSequence
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Canonical upper-truncation map.** The full-interval spectral map
$H^n_Y(\bot,q)\to H^n_Y(\bot,\top)$ is the image of
$\tau^{<q}X\to X$ under $R^+F$ and degree-$n$ homology.

Source: derived here. -/
theorem nativeRightDerivedPostnikovSpectralStepMap_eq
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (F.nativeRightDerivedPostnikovSpectralObject X).
        stableIntervalStepToAbutment n (q : EInt) =
      F.nativeRightDerivedPostnikovTruncLTMap X q n := by
  change (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map
        ((((DerivedCategory.Plus.TStructure.t (C := C)).eTruncLT.map
          (homOfLE (show (q : EInt) ≤ ⊤ from le_top))).app X) ≫ 𝟙 X)) = _
  simp only [eTruncLT_map_eq_truncLTι, Category.comp_id]
  rfl

/-- **Canonical image at every cut.** Equality of the original maps gives
an isomorphism from the spectral cut image to the existing truncation image.

Source: derived here. -/
def nativeRightDerivedPostnikovImageTermIso
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.obj q ≅
      (F.nativeRightDerivedPostnikovFilteredObject X n).filtration.obj q :=
  image.eqToIso (F.nativeRightDerivedPostnikovSpectralStepMap_eq X n q)

/-- **The same canonical filtration.** The two image presentations identify
through the image isomorphisms; their ordinary cohomology target is unchanged.

Source: derived here. -/
def nativeRightDerivedPostnikovCanonicalFiltrationIso
    (X : DerivedCategory.Plus C) (n : ℤ) :
    F.nativeRightDerivedPostnikovAbutmentFiltration X n ≅
      F.nativeRightDerivedPostnikovFilteredObject X n :=
  FilteredObject.isoMk (Iso.refl _)
    (fun q => F.nativeRightDerivedPostnikovImageTermIso X n q) (by
      intro q
      change (image.eqToIso (F.nativeRightDerivedPostnikovSpectralStepMap_eq X n q)).hom ≫
          image.ι (F.nativeRightDerivedPostnikovTruncLTMap X q n) =
        image.ι ((F.nativeRightDerivedPostnikovSpectralObject X).
          stableIntervalStepToAbutment n (q : EInt)) ≫ 𝟙 _ ≫ 𝟙 _
      simpa only [Category.comp_id] using
        (image.eq_fac (F.nativeRightDerivedPostnikovSpectralStepMap_eq X n q)).symm)

/-- **Identity on the ordinary target.** The canonical filtration comparison
acts by the identity on $H^n(R^+F(X))$.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovCanonicalFiltrationIso_hom
    (X : DerivedCategory.Plus C) (n : ℤ) :
    (F.nativeRightDerivedPostnikovCanonicalFiltrationIso X n).hom.hom = 𝟙 _ := rfl

/-- **Original image inclusion.** Each component of the canonical comparison
retains the inclusion of the spectral image into the ordinary target.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalFiltrationIso_inclusion
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (F.nativeRightDerivedPostnikovCanonicalFiltrationIso X n).hom.natTrans.app q ≫
        (F.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app q =
      (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.ι.app q := by
  simpa only [nativeRightDerivedPostnikovCanonicalFiltrationIso_hom, Category.comp_id]
    using (F.nativeRightDerivedPostnikovCanonicalFiltrationIso X n).hom.comm q

/-- **Colimit of the canonical integer filtration.** The full truncation image
at $q=n+1$ makes the original target the colimit of the complete integer diagram.

Source: derived here. -/
def nativeRightDerivedPostnikovCanonicalIntegerIsColimit
    (X : DerivedCategory.Plus C) (n : ℤ) :
    IsColimit (Filtration.linearFullStepCocone
      (F.nativeRightDerivedPostnikovFilteredObject X n).filtration) := by
  letI : IsIso ((F.nativeRightDerivedPostnikovFilteredObject X n).
      filtration.ι.app (n + 1)) :=
    F.nativeRightDerivedPostnikovFilteredObject_ι_isIso X n (n + 1) (by omega)
  exact Filtration.linearFullStepCoconeIsColimit
    (F.nativeRightDerivedPostnikovFilteredObject X n).filtration (n + 1)

section Infinity

variable [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]

/-- **Genuine infinity grade of the canonical filtration.** The original
integer Postnikov infinity term $E_\infty^{p,q}$ is the adjacent grade of the
canonical truncation-image filtration on $H^{p+q}(R^+F(X))$.

Source: derived here. -/
def nativeRightDerivedPostnikovInfinityCanonicalGradeIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q) ≅
      FilteredObject.gradedPiece (homOfLE (show q ≤ q + 1 by omega))
        (F.nativeRightDerivedPostnikovFilteredObject X (p + q)) :=
  F.nativeRightDerivedPostnikovInfinityGradeIso X a p q hp hq ≪≫
    (FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))).mapIso
      (F.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))

/-- **Canonical quotient reader to infinity.** The original upper image term
maps to infinity by its cokernel projection and the inverse of the earned grade Iso.

Source: derived here. -/
def nativeRightDerivedPostnikovCanonicalInfinityReader
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    (F.nativeRightDerivedPostnikovFilteredObject X (p + q)).filtration.obj (q + 1) ⟶
      nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q) :=
  cokernel.π ((F.nativeRightDerivedPostnikovFilteredObject X (p + q)).
      filtration.diagram.map (homOfLE (show q ≤ q + 1 by omega))) ≫
    (F.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).inv

/-- **Original cokernel projection.** Composing the canonical reader with the
genuine infinity-grade Iso gives exactly the canonical quotient projection.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalInfinityReader_grade
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    F.nativeRightDerivedPostnikovCanonicalInfinityReader X a p q hp hq ≫
        (F.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).hom =
      cokernel.π ((F.nativeRightDerivedPostnikovFilteredObject X (p + q)).
        filtration.diagram.map (homOfLE (show q ≤ q + 1 by omega))) := by
  simp only [nativeRightDerivedPostnikovCanonicalInfinityReader, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Epimorphic canonical reader.** The reader is the original quotient
projection followed by an isomorphism.

Source: derived here. -/
instance nativeRightDerivedPostnikovCanonicalInfinityReader_epi
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    Epi (F.nativeRightDerivedPostnikovCanonicalInfinityReader X a p q hp hq) := by
  unfold nativeRightDerivedPostnikovCanonicalInfinityReader
  infer_instance

end Infinity

end CategoryTheory.Functor

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityWindow
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedFinitePostnikovFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageFiltration
import Mathlib.Tactic

/-!
# Original Postnikov infinity grades on ordinary right-derived homology

The full spectral interval of the original Postnikov sequence has the
canonical ordinary right-derived homology reader. Transport its image
filtration along that actual reader, retaining the original cut images
and transitions. Below the original input bound the images are zero;
above the total degree they are full. The canonical finite window is
therefore exhaustive, and its grades are the genuine infinity terms of
the same original integer-indexed Postnikov sequence.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian CategoryTheory.Abelian.SpectralObject
open CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Integer cuts in the extended interval index.** Send an integer cut to
the same finite cut of the native Postnikov spectral object.

Source: derived here. -/
def postnikovIntegerIntervalFunctor : ℤ ⥤ EInt where
  obj q := (q : EInt)
  map f := homOfLE (by simpa using leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Original spectral image filtration on ordinary homology.** Filter
$H^n(R^+F(X))$ by the original full-interval images at the integer cuts. The
embedding is transported only through the canonical native full-interval reader.

Source: derived here. -/
def nativeRightDerivedPostnikovAbutmentFiltration
    (X : DerivedCategory.Plus C) (n : ℤ) : FilteredObject D ℤ := by
  let Y := F.nativeRightDerivedPostnikovSpectralObject X
  exact
    { X := (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X)
      filtration.toMonoOver := postnikovIntegerIntervalFunctor ⋙
        (Y.abutmentImageFilteredObject n).filtration.toMonoOver ⋙
          MonoOver.map (F.nativeRightDerivedPostnikovFullIntervalIso X n).hom }

/-- **Original cut image object.** The ordinary abutment filtration keeps
the original spectral image object at each cut.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovAbutmentFiltration_obj
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.obj q =
      image ((F.nativeRightDerivedPostnikovSpectralObject X).
        stableIntervalStepToAbutment n (q : EInt)) := rfl

/-- **Original cut inclusion.** The image inclusion is followed by the
canonical full-interval map to ordinary right-derived homology.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovAbutmentFiltration_ι
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.ι.app q =
      image.ι ((F.nativeRightDerivedPostnikovSpectralObject X).
        stableIntervalStepToAbutment n (q : EInt)) ≫
          (F.nativeRightDerivedPostnikovFullIntervalIso X n).hom := rfl

/-- **Original ordered image transition.** The ordinary filtration keeps
the same spectral image map at every pair of integer cuts.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovAbutmentFiltration_map
    (X : DerivedCategory.Plus C) (n : ℤ) {i j : ℤ} (hij : i ≤ j) :
    (F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.diagram.map
        (homOfLE hij) =
      (F.nativeRightDerivedPostnikovSpectralObject X).stableIntervalImageMap n
        (show (i : EInt) ≤ (j : EInt) by simpa using hij) := rfl

/-- **Zero original images below the input bound.** A cut $q\le a$ gives
the image of a zero native spectral interval when the original input starts at $a$.

Source: derived here. -/
theorem nativeRightDerivedPostnikovAbutmentFiltration_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (n q : ℤ) (hqa : q ≤ a) :
    IsZero ((F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.obj q) := by
  let Y := F.nativeRightDerivedPostnikovSpectralObject X
  have h : IsZero (Y.stableIntervalStep n (q : EInt)) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_upper_le X a (⊥ : EInt) (q : EInt)
      bot_le (by simpa using hqa) n
  exact IsZero.of_epi (Y.stableIntervalStepToImage n (q : EInt)) h

/-- **Full original images above the total degree.** If $n<q$, the outside
interval $[q,\top)$ has zero cohomology in degrees $n-1,n$. The two adjacent
native exact complexes make the original step-to-full map invertible.

Source: derived here. -/
theorem nativeRightDerivedPostnikovAbutmentFiltration_ι_isIso
    (X : DerivedCategory.Plus C) (n q : ℤ) (hnq : n < q) :
    IsIso ((F.nativeRightDerivedPostnikovAbutmentFiltration X n).filtration.ι.app q) := by
  let Y := F.nativeRightDerivedPostnikovSpectralObject X
  have h0 : IsZero ((Y.H (n - 1)).obj
      (mk₁ (homOfLE (show (q : EInt) ≤ (⊤ : EInt) from le_top)))) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X (q : EInt) (⊤ : EInt)
      le_top (n - 1) (by simpa using (show n - 1 < q by omega))
  have h1 : IsZero ((Y.H n).obj
      (mk₁ (homOfLE (show (q : EInt) ≤ (⊤ : EInt) from le_top)))) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X (q : EInt) (⊤ : EInt)
      le_top n (by simpa using hnq)
  letI : IsIso (Y.stableIntervalStepToAbutment n (q : EInt)) := by
    change IsIso ((Y.H n).map
      (homMk₁ (𝟙 (⊥ : EInt)) (homOfLE (show (q : EInt) ≤ ⊤ from le_top))
        (by subsingleton)))
    rw [show homMk₁ (𝟙 (⊥ : EInt)) (homOfLE (show (q : EInt) ≤ ⊤ from le_top))
          (by subsingleton) =
        twoδ₂Toδ₁ (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))
          (homOfLE (show (q : EInt) ≤ ⊤ from le_top))
          (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)) (by subsingleton) from
      Subsingleton.elim _ _]
    exact Y.stableWindowFirstIntervalMap_isIso n _ _ _ _ h0 h1
  letI : Epi (image.ι (Y.stableIntervalStepToAbutment n (q : EInt))) :=
    epi_of_epi_fac (image.fac (Y.stableIntervalStepToAbutment n (q : EInt)))
  letI : IsIso (image.ι (Y.stableIntervalStepToAbutment n (q : EInt))) :=
    isIso_of_mono_of_epi _
  rw [nativeRightDerivedPostnikovAbutmentFiltration_ι]
  infer_instance

/-- **Canonical finite original abutment filtration.** Restrict the original
spectral image filtration to $a,\ldots,a+\max(n-a+1,0)$, retaining the actual
ordinary $H^n(R^+F(X))$ target.

Source: derived here. -/
def nativeRightDerivedPostnikovFiniteAbutment
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    FilteredObject D (Fin ((n - a + 1).toNat + 1)) :=
  (FilteredObject.reindexFunctor
    (finitePostnikovCutFunctor a (n - a + 1).toNat)).obj
      (F.nativeRightDerivedPostnikovAbutmentFiltration X n)

/-- **Finite original image transition.** At finite cuts $i\le j$, the map is
the original spectral image map between integer cuts $a+i$ and $a+j$.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedPostnikovFiniteAbutment_map
    (X : DerivedCategory.Plus C) (n a : ℤ)
    {i j : Fin ((n - a + 1).toNat + 1)} (hij : i ≤ j) :
    (F.nativeRightDerivedPostnikovFiniteAbutment X n a).filtration.diagram.map
        (homOfLE hij) =
      (F.nativeRightDerivedPostnikovSpectralObject X).stableIntervalImageMap n
        (show ((a + i.val : ℤ) : EInt) ≤ ((a + j.val : ℤ) : EInt) by
          have h : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
          simpa using (show a + (i.val : ℤ) ≤ a + j.val by omega)) := rfl

/-- **Zero first finite original image.** The original input bound makes
the first term of the canonical finite spectral image filtration zero.

Source: derived here. -/
theorem nativeRightDerivedPostnikovFiniteAbutment_bottom_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (n : ℤ) :
    IsZero ((F.nativeRightDerivedPostnikovFiniteAbutment X n a).filtration.obj
      (⊥ : Fin ((n - a + 1).toNat + 1))) := by
  simpa only [nativeRightDerivedPostnikovFiniteAbutment, FilteredObject.reindexFunctor,
    finitePostnikovCutFunctor, Fin.val_zero, Nat.cast_zero, add_zero] using
    F.nativeRightDerivedPostnikovAbutmentFiltration_isZero X a n a le_rfl

/-- **Full last finite original image.** The canonical last cut is above
the total degree, so its original image inclusion is an isomorphism.

Source: derived here. -/
instance nativeRightDerivedPostnikovFiniteAbutment_top_isIso
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    IsIso ((F.nativeRightDerivedPostnikovFiniteAbutment X n a).filtration.ι.app
      (⊤ : Fin ((n - a + 1).toNat + 1))) := by
  simpa only [nativeRightDerivedPostnikovFiniteAbutment, FilteredObject.reindexFunctor,
    finitePostnikovCutFunctor] using
    F.nativeRightDerivedPostnikovAbutmentFiltration_ι_isIso X n
      (a + ((n - a + 1).toNat : ℤ)) (finitePostnikovCanonicalCut_bound n a)

/-- **Finite original abutment exhaustion.** The actual ordinary right-derived
homology is the colimit of its canonical finite original spectral images.

Source: derived here. -/
def nativeRightDerivedPostnikovFiniteAbutmentIsColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    IsColimit (Filtration.fullTopCocone
      (F.nativeRightDerivedPostnikovFiniteAbutment X n a).filtration) :=
  Filtration.fullTopCoconeIsColimit _

section Infinity

variable [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]

/-- **Same-sequence infinity grade on the ordinary target.** At $p\ge0,q\ge a$,
the original Postnikov infinity object is the adjacent grade of the original
spectral image filtration on $H^{p+q}(R^+F(X))$.

Source: derived here. -/
def nativeRightDerivedPostnikovInfinityGradeIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q) ≅
      FilteredObject.gradedPiece (homOfLE (show q ≤ q + 1 by omega))
        (F.nativeRightDerivedPostnikovAbutmentFiltration X (p + q)) :=
  F.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq

/-- **Genuine infinity grades of the canonical finite original filtration.**
For $i\in\mathrm{Fin}(\max(n-a+1,0))$, put $q=a+i$ and $p=n-q$. The original
Postnikov infinity term $E_\infty^{p,q}$ is the adjacent grade of the canonical
finite image filtration on the same ordinary $H^n(R^+F(X))$ target.

Source: derived here. -/
def nativeRightDerivedPostnikovFiniteInfinityGradeIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (n : ℤ)
    (i : Fin (n - a + 1).toNat) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X)
        (n - (a + i.val), a + i.val) ≅
      FilteredObject.gradedPiece
        (homOfLE (show i.castSucc ≤ i.succ by change i.val ≤ i.val + 1; omega))
        (F.nativeRightDerivedPostnikovFiniteAbutment X n a) := by
  have hp : 0 ≤ n - (a + (i.val : ℤ)) := by have hi := i.isLt; omega
  have hq : a ≤ a + (i.val : ℤ) := by omega
  change nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X)
      (n - (a + i.val), a + i.val) ≅
    cokernel ((F.nativeRightDerivedPostnikovFiniteAbutment X n a).
      filtration.diagram.map
        (homOfLE (show i.castSucc ≤ i.succ by change i.val ≤ i.val + 1; omega)))
  rw [nativeRightDerivedPostnikovFiniteAbutment_map]
  simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    add_assoc, sub_add_cancel] using
    F.nativeRightDerivedPostnikovInfinityImageGradeIso X a
      (n - (a + i.val)) (a + i.val) hp hq

end Infinity

end CategoryTheory.Functor

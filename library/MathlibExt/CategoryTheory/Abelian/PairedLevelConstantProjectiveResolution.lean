/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import MathlibExt.CategoryTheory.Abelian.PairedLevelProjectiveExact

/-!
# A specified projective resolution of the paired-level constant diagram

The actual free representable complex, its augmentation, and the proved
pointwise exactness assemble into the native `ProjectiveResolution` record.
No hypothesis of projectivity, augmentation epicity, or a homology
identification is supplied by the caller.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CategoryTheory.PairedLevelProjectiveComplex

open CategoryTheory Limits

private theorem complex_d_succ (n : ℕ) : complex.d (n + 1) n = d n :=
  ChainComplex.of_d obj d n

private theorem complex_d_augmentation : complex.d 1 0 ≫ augmentation = 0 :=
  Eq.trans
    (congrArg (fun f : obj 1 ⟶ obj 0 => f ≫ augmentation) (complex_d_succ 0))
    d_augmentation

private theorem shortComplexExact_of_components
    {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    {w : f ≫ g = 0} (w' : f' ≫ g' = 0)
    (hf : f' = f) (hg : g' = g) (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f' g' w').Exact := by
  cases hf
  cases hg
  exact h

/-- The constant augmentation is the actual chain map to the native single complex. -/
def π : complex ⟶ (ChainComplex.single₀ (PL ⥤ AddCommGrpCat)).obj constant :=
  (ChainComplex.toSingle₀Equiv complex constant).symm
    ⟨augmentation, by
      have hd : complex.d 1 0 = d 0 := ChainComplex.of_d obj d 0
      exact Eq.trans (congrArg (fun f : obj 1 ⟶ obj 0 => f ≫ augmentation) hd)
        d_augmentation⟩

/-- Exactness of the actual consecutive maps gives positive-degree exactness. -/
theorem complex_exactAt_succ (n : ℕ) : complex.ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff' complex (n + 2) (n + 1) n (by simp) (by simp)).2
  have hf : complex.d (n + 2) (n + 1) = d (n + 1) := complex_d_succ (n + 1)
  have hg : complex.d (n + 1) n = d n := complex_d_succ n
  change (ShortComplex.mk (complex.d (n + 2) (n + 1)) (complex.d (n + 1) n)
    (complex.d_comp_d (n + 2) (n + 1) n)).Exact
  exact shortComplexExact_of_components (complex.d_comp_d (n + 2) (n + 1) n)
    hf hg (consecutive_exact n)

private theorem quasiIso_toSingle₀
    {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℕ) (Z : C)
    (f : K.X 0 ⟶ Z) (hf : K.d 1 0 ≫ f = 0)
    (hExact : (ShortComplex.mk (K.d 1 0) f hf).Exact) (hEpi : Epi f)
    (hSucc : ∀ n : ℕ, K.ExactAt (n + 1)) :
    QuasiIso ((ChainComplex.toSingle₀Equiv K Z).symm ⟨f, hf⟩) := by
  let L : ChainComplex C ℕ := (ChainComplex.single₀ C).obj Z
  let a : K ⟶ L := (ChainComplex.toSingle₀Equiv K Z).symm ⟨f, hf⟩
  have h (i : ℕ) : QuasiIsoAt a i := by
    cases i with
    | zero =>
      let φ : K.sc' 1 0 0 ⟶ L.sc' 1 0 0 :=
        (HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map a
      have hφ : φ.τ₂ = f :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := K) (X := Z) f hf
      have hz : K.d 1 0 ≫ φ.τ₂ = 0 :=
        Eq.trans (congrArg (fun g : K.X 0 ⟶ Z => K.d 1 0 ≫ g) hφ) hf
      have hExactφ : (ShortComplex.mk (K.d 1 0) φ.τ₂ hz).Exact :=
        shortComplexExact_of_components hz rfl hφ hExact
      have hEpiφ : Epi φ.τ₂ :=
        Eq.mpr (congrArg (fun g : K.X 0 ⟶ Z => Epi g) hφ) hEpi
      have hKg : (K.sc' 1 0 0).g = 0 := K.shape 0 0 (by simp)
      have hLf : (L.sc' 1 0 0).f = 0 := rfl
      have hLg : (L.sc' 1 0 0).g = 0 := rfl
      have hQi : ShortComplex.QuasiIso φ :=
        (ShortComplex.quasiIso_iff_of_zeros' φ hKg hLf hLg).2 ⟨hExactφ, hEpiφ⟩
      exact (ChainComplex.quasiIsoAt₀_iff a).2 hQi
    | succ n =>
      have hL : L.ExactAt (n + 1) := ChainComplex.exactAt_succ_single_obj Z n
      have hK : K.ExactAt (n + 1) := hSucc n
      exact (quasiIsoAt_iff_exactAt' (K := K) (L := L) a (n + 1) hL).2 hK
  exact ⟨h⟩

/-- The actual constant augmentation is a quasi-isomorphism in every degree. -/
instance π_quasiIso : QuasiIso π := by
  have hExact : (ShortComplex.mk (complex.d 1 0) augmentation complex_d_augmentation).Exact :=
    shortComplexExact_of_components complex_d_augmentation (complex_d_succ 0) rfl
      augmentation_exact
  exact quasiIso_toSingle₀ (C := PL ⥤ AddCommGrpCat) complex constant
    augmentation complex_d_augmentation hExact augmentation_epi complex_exactAt_succ

/-- The specified native projective resolution of the actual constant diagram. -/
def resolution : ProjectiveResolution constant where
  complex := complex
  projective n := by
    change Projective (obj n)
    exact CategoryTheory.PairedLevelProjectiveComplex.projective n
  π := π
  quasiIso := π_quasiIso

end CategoryTheory.PairedLevelProjectiveComplex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.ZMod.Basic

/-!
# Integral presentations for the six-nine balance client

The short exact presentation `ℤ —×n→ ℤ → ZMod n` gives its two-term
projective resolution through `ProjectiveResolution.ofPresentation`.
Multiplication by two on the six-residue presentation lifts the same
source map, with its original augmentation unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace MathlibExtTest.DerivedBifunctor.IntegerSixNine

abbrev C := ModuleCat.{0} ℤ
abbrev integral : C := ModuleCat.of ℤ ℤ
abbrev residue (n : ℕ) : C := ModuleCat.of ℤ (ZMod n)

def multiplication (n : ℕ) : integral ⟶ integral :=
  ModuleCat.ofHom ((n : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

def quotientMap (n : ℕ) : integral ⟶ residue n :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod n)).toIntLinearMap)

def presentation (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (multiplication n) (quotientMap n) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((n : ℤ) • x : ℤ) : ZMod n) = 0
    rw [smul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨x, rfl⟩)

theorem presentation_exact (n : ℕ) :
    Function.Exact (multiplication n) (quotientMap n) := by
  intro x
  change (x : ZMod n) = 0 ↔ ∃ y : ℤ, (n : ℤ) • y = x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa only [smul_eq_mul] using hy.symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa only [smul_eq_mul] using hy.symm⟩

theorem presentation_shortExact (n : ℕ) (hn : (n : ℤ) ≠ 0) :
    (presentation n).ShortExact := by
  have hinj : Function.Injective (multiplication n) := by
    change Function.Injective (fun x : ℤ => (n : ℤ) • x)
    intro x y h
    simp only [smul_eq_mul] at h
    exact mul_left_cancel₀ hn h
  have hsurj : Function.Surjective (quotientMap n) := by
    change Function.Surjective (fun x : ℤ => (x : ZMod n))
    exact ZMod.intCast_surjective
  exact ModuleCat.shortComplex_shortExact (presentation n) (presentation_exact n) hinj hsurj

def resolution (n : ℕ) (hn : (n : ℤ) ≠ 0) : ProjectiveResolution (residue n) := by
  have hProjective : Projective integral :=
    ModuleCat.projective_of_free (M := integral) (Module.Basis.singleton Unit ℤ)
  exact @ProjectiveResolution.ofPresentation C _ _ (presentation n)
    (presentation_shortExact n hn) hProjective hProjective

abbrev P := resolution 6 (by decide)
abbrev Q := resolution 9 (by decide)

theorem resolution_d (n : ℕ) (hn : (n : ℤ) ≠ 0) :
    (resolution n hn).complex.d 1 0 = multiplication n := by
  change (ProjectiveResolution.presentationComplex (presentation n)).d 1 0 =
    (presentation n).f
  exact ProjectiveResolution.presentationComplex_d_zero (presentation n)

theorem resolution_augmentation (n : ℕ) (hn : (n : ℤ) ≠ 0) :
    (resolution n hn).π.f 0 = quotientMap n := by
  change (ProjectiveResolution.presentationAugmentation (presentation n)).f 0 =
    (presentation n).g
  exact ProjectiveResolution.presentationAugmentation_f_zero (presentation n)

theorem resolution_augmentation_succ (n : ℕ) (hn : (n : ℤ) ≠ 0) (i : ℕ) :
    (resolution n hn).π.f (i + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (residue n)
    (i + 1) (Nat.succ_ne_zero i)).eq_of_tgt _ _

theorem resolution_d_succ (n : ℕ) (hn : (n : ℤ) ≠ 0) (i : ℕ) :
    (resolution n hn).complex.d (i + 2) (i + 1) = 0 := by
  change (ProjectiveResolution.presentationComplex (presentation n)).d (i + 2) (i + 1) = 0
  exact ProjectiveResolution.presentationComplex_d_succ (presentation n) i

def sourceTwo : residue 6 ⟶ residue 6 := (2 : ℤ) • 𝟙 (residue 6)
def liftTwo : P.complex ⟶ P.complex := (2 : ℤ) • 𝟙 P.complex

theorem liftTwo_augmentation : liftTwo.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ sourceTwo := by
  let target : C := ((ChainComplex.single₀ C).obj (residue 6)).X 0
  let augmentation : P.complex.X 0 ⟶ target := P.π.f 0
  change ((2 : ℕ) • (𝟙 P.complex)).f 0 ≫ augmentation =
    augmentation ≫ ((2 : ℕ) • 𝟙 target)
  simp only [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f, nsmul_comp,
    Category.id_comp]
  have hComp : augmentation ≫ ((2 : ℕ) • 𝟙 target) =
      (2 : ℕ) • (augmentation ≫ 𝟙 target) :=
    Preadditive.comp_nsmul augmentation (𝟙 target) 2
  have hId : (2 : ℕ) • (augmentation ≫ 𝟙 target) = (2 : ℕ) • augmentation :=
    congrArg (fun f : P.complex.X 0 ⟶ target => (2 : ℕ) • f)
      (Category.comp_id augmentation)
  exact (hComp.trans hId).symm

theorem sourceTwo_one : sourceTwo (1 : ZMod 6) = 2 := by decide

end MathlibExtTest.DerivedBifunctor.IntegerSixNine

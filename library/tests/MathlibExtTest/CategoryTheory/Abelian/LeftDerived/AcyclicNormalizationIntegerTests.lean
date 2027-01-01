/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.AcyclicResolutionSignedCorrection
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Tactic

/-!
# Nonzero integer normalization and a projective acyclic comparison

The triangular normalization acts on the regular integer module by minus one in degrees one
and two and by one in degree three. Its action on three and its inverse are observed on that
nonzero module. For an actual projective resolution, native projectivity earns termwise
acyclicity, and the corrected degree-zero comparison carries the derived class of three to
the resolution homology class with the same normalized coefficient.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.AcyclicNormalizationInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev N : C := ModuleCat.of ℤ ℤ
private abbrev F : C ⥤ C := 𝟭 C
private def signIso (n : ℕ) : N ≅ N :=
  ProjectiveResolution.acyclicResolutionNormalizationIso N n

private theorem sign_one : ProjectiveResolution.acyclicResolutionNormalizationSign 1 = -1 :=
  ProjectiveResolution.acyclicResolutionNormalizationSign_one

private theorem sign_two : ProjectiveResolution.acyclicResolutionNormalizationSign 2 = -1 := by
  rw [ProjectiveResolution.acyclicResolutionNormalizationSign_closed]
  norm_num

private theorem sign_three : ProjectiveResolution.acyclicResolutionNormalizationSign 3 = 1 := by
  rw [ProjectiveResolution.acyclicResolutionNormalizationSign_closed]
  norm_num

example : (signIso 1).hom.hom (3 : ℤ) = -3 := by
  change (ProjectiveResolution.acyclicResolutionNormalizationSign 1) • (3 : ℤ) = -3
  rw [sign_one]
  norm_num

example : (signIso 2).hom.hom (3 : ℤ) = -3 := by
  change (ProjectiveResolution.acyclicResolutionNormalizationSign 2) • (3 : ℤ) = -3
  rw [sign_two]
  norm_num

example : (signIso 3).hom.hom (3 : ℤ) = 3 := by
  change (ProjectiveResolution.acyclicResolutionNormalizationSign 3) • (3 : ℤ) = 3
  rw [sign_three]
  norm_num

example : (signIso 1).inv.hom (-3 : ℤ) = 3 := by
  change (ProjectiveResolution.acyclicResolutionNormalizationSign 1) • (-3 : ℤ) = 3
  rw [sign_one]
  norm_num

private def P : ProjectiveResolution N := ProjectiveResolution.of N
private def hP : ∀ q n : ℕ, IsZero ((F.leftDerived (n + 1)).obj (P.complex.X q)) :=
  ProjectiveResolution.normalizationProjectiveTerms_acyclic P F
private def zeroIso : (F.leftDerived 0).obj N ≅ N :=
  (Functor.leftDerivedZeroIsoSelf F).app N
private def derivedThree : (F.leftDerived 0).obj N := zeroIso.inv.hom (3 : ℤ)
private def corrected : (F.leftDerived 0).obj N ≅
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homology 0 :=
  ProjectiveResolution.normalizedAcyclicProjectiveComparison P F hP 0
private def detector : ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homology 0
    ⟶ N := (P.isoLeftDerivedObj F 0).inv ≫ zeroIso.hom

private theorem corrected_value : detector.hom (corrected.hom.hom derivedThree) = (3 : ℤ) := by
  have hc : corrected.hom = (P.isoLeftDerivedObj F 0).hom :=
    ProjectiveResolution.normalizedAcyclicProjectiveComparison_hom P F hP 0
  have h : corrected.hom ≫ detector = zeroIso.hom := by
    calc
      _ = (P.isoLeftDerivedObj F 0).hom ≫ (P.isoLeftDerivedObj F 0).inv ≫ zeroIso.hom :=
        congrArg (fun f => f ≫ detector) hc
      _ = zeroIso.hom := (P.isoLeftDerivedObj F 0).hom_inv_id_assoc zeroIso.hom
  have hv := congrArg
    (fun f : (F.leftDerived 0).obj N ⟶ N => f.hom derivedThree) h
  exact hv.trans (ModuleCat.hom_inv_apply zeroIso (3 : ℤ))

example : detector.hom (corrected.hom.hom derivedThree) = (3 : ℤ) := corrected_value

example : corrected.hom.hom derivedThree ≠ 0 := by
  intro hzero
  have hz : detector.hom (corrected.hom.hom derivedThree) = 0 :=
    (congrArg detector.hom hzero).trans detector.hom.map_zero
  have : (3 : ℤ) = 0 := corrected_value.symm.trans hz
  norm_num at this

example : ∀ q n : ℕ, IsZero ((F.leftDerived (n + 1)).obj (P.complex.X q)) := hP

example :
    (F.leftDerivedObjIsoHomologyOfAcyclicResolution P.complex P.π hP 1).hom =
      -(P.isoLeftDerivedObj F 1).hom := by
  simpa only [sign_one, neg_one_zsmul] using
    ProjectiveResolution.normalizationAcyclicProjective_hom P F hP 1

end MathlibExtTest.AcyclicNormalizationInteger

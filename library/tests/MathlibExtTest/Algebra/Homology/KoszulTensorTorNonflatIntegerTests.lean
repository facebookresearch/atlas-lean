/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KoszulComplexTensorTor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega
import all MathlibExt.Algebra.Homology.KoszulComplexFamilyBaseChange

/-!
# Positive Koszul–Tor comparison with nonflat integer coefficients

The ordered family has one generator, two, over the integers. Its Koszul
projective resolution has quotient ℤ/(2). Tensoring with ℤ/2 gives a
nonzero degree-one cycle before applying the public Tor comparison.
The mapped family over ℤ/2 is zero, and an independent exterior-degree-one
coordinate descends through native homology to read one on the result.

The Tor input is obtained from the supplied Koszul projective resolution's
native computation. It is not selected using the inverse of the comparison
under test, and the coefficient algebra is proved nonflat over ℤ.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace MathlibExtTest.KoszulTensorTorNonflatInteger

private abbrev S := ZMod 2
private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{0} S
private abbrev N : C := ModuleCat.of ℤ S
private def a : Fin 1 → ℤ := fun _ => 2
private abbrev scalarRestriction : D ⥤ C :=
  ModuleCat.restrictScalars (algebraMap ℤ S)

private theorem a_weaklyRegular :
    RingTheory.Sequence.IsWeaklyRegular ℤ (List.ofFn a) := by
  have h : IsSMulRegular ℤ (2 : ℤ) := by
    change Function.Injective (fun z : ℤ => (2 : ℤ) * z)
    intro x y hxy
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hxy
  simpa [a, List.ofFn_succ, List.ofFn_zero] using
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff ℤ (2 : ℤ)).2 h

private theorem coefficient_nonflat : ¬ Module.Flat ℤ S := by
  intro hf
  have hr : IsRegular (2 : ℤ) := IsRegular.of_ne_zero (by decide)
  have hz : (2 : ℤ) • (1 : S) = 0 := by decide
  have hinj : IsSMulRegular S (2 : ℤ) :=
    @Module.Flat.isSMulRegular_of_isRegular ℤ S _ _ _ (2 : ℤ) hr hf
  exact one_ne_zero (hinj (hz.trans (smul_zero (2 : ℤ)).symm))

private abbrev B := KoszulComplex.familyComplex ℤ a
private abbrev F : C ⥤ C := (tensoringLeft C).obj N
private abbrev K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj B
private abbrev BS :=
  KoszulComplex.familyComplex S (KoszulComplex.mappedFamily ℤ S a)
private abbrev T :=
  (scalarRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).obj BS
private abbrev comparison : K ≅ T :=
  KoszulComplex.tensorFamilyComplexIsoRestrictedMappedFamily ℤ S a

private theorem mappedFunctional_zero :
    KoszulComplex.familyFunctional S (KoszulComplex.mappedFamily ℤ S a) = 0 := by
  have hzero (i : Fin 1) : KoszulComplex.mappedFamily ℤ S a i = (0 : S) := by
    change ((2 : ℤ) : S) = (0 : S)
    decide
  apply LinearMap.ext
  intro v
  change (Fintype.linearCombination S (KoszulComplex.mappedFamily ℤ S a)) v = (0 : S)
  simp only [Fintype.linearCombination_apply, hzero, smul_zero, Finset.sum_const_zero]

private theorem mapped_d_succ_zero (j : ℕ) : BS.d (j + 1) j = 0 := by
  let functional := KoszulComplex.familyFunctional S (KoszulComplex.mappedFamily ℤ S a)
  have hd : BS.d (j + 1) j =
      ModuleCat.ofHom (KoszulComplex.differential S (Fin 1 → S) functional j) :=
    KoszulComplex.complex_d_succ S (Fin 1 → S) functional j
  have hzero : KoszulComplex.differential S (Fin 1 → S) functional j = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change KoszulComplex.differential S (Fin 1 → S)
      (KoszulComplex.familyFunctional S (KoszulComplex.mappedFamily ℤ S a)) j
      (exteriorPower.ιMulti S (j + 1) v) = 0
    simp only [KoszulComplex.differential_apply_ιMulti, mappedFunctional_zero,
      LinearMap.zero_apply, zero_smul, smul_zero, Finset.sum_const_zero]
  exact hd.trans ((congrArg ModuleCat.ofHom hzero).trans ModuleCat.ofHom_zero)

private theorem restricted_d_succ_zero (j : ℕ) : T.d (j + 1) j = 0 := by
  change scalarRestriction.map (BS.d (j + 1) j) = 0
  rw [mapped_d_succ_zero, Functor.map_zero]

private theorem tensor_d_succ_zero (j : ℕ) : K.d (j + 1) j = 0 := by
  apply (cancel_mono (comparison.hom.f j)).1
  rw [CategoryTheory.Limits.zero_comp]
  have h := comparison.hom.comm (j + 1) j
  rw [restricted_d_succ_zero, CategoryTheory.Limits.comp_zero] at h
  exact h.symm

private def vectorR : Fin 1 → ℤ := Pi.single 0 1
private def vectorS : Fin 1 → S := Pi.single 0 1
private def wedgeR : ⋀[ℤ]^1 (Fin 1 → ℤ) :=
  exteriorPower.ιMulti ℤ 1 (fun _ => vectorR)
private def wedgeS : ⋀[S]^1 (Fin 1 → S) :=
  exteriorPower.ιMulti S 1 (fun _ => vectorS)

private def point : K.X 1 := (1 : S) ⊗ₜ[ℤ] wedgeR

private def readS : BS.X 1 ⟶ ModuleCat.of S S :=
  ModuleCat.ofHom
    ((LinearMap.proj (0 : Fin 1)).comp
      (exteriorPower.oneEquiv S (Fin 1 → S)).toLinearMap)

private def read : T.X 1 ⟶ scalarRestriction.obj (ModuleCat.of S S) :=
  scalarRestriction.map readS

private theorem read_wedge : read wedgeS = (1 : S) := by
  change (exteriorPower.oneEquiv S (Fin 1 → S) wedgeS) 0 = 1
  rw [wedgeS, exteriorPower.oneEquiv_ιMulti]
  simp [vectorS]

/-- This is a value of the actual published tensor-to-mapped-family map. -/
private theorem comparison_point : comparison.hom.f 1 point = wedgeS := by
  change
    (KoszulComplex.tensorFamilyComplexIsoRestrictedMappedFamily ℤ S a).hom.f 1
      ((1 : S) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => vectorR)) = wedgeS
  simp only [KoszulComplex.tensorFamilyComplexIsoRestrictedMappedFamily,
    Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  change scalarRestriction.map ((KoszulComplex.familyBaseChangeUnliftIso ℤ S a).hom.f 1)
      ((KoszulComplex.tensorFamilyBaseChangeComponentIso ℤ S a 1).hom
        ((1 : S) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => vectorR))) = wedgeS
  rw [KoszulComplex.tensorFamilyBaseChangeComponentIso_hom_apply]
  change (KoszulComplex.familyBaseChangeUnliftIso ℤ S a).hom.f 1
      ((1 : S) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => vectorR)) = wedgeS
  let base : D :=
    (KoszulComplex.baseChangeComplex ℤ S (Fin 1 → ℤ) (KoszulComplex.familyFunctional ℤ a)).X 1
  let lifted : D := (KoszulComplex.familyBaseChangeTargetComplex ℤ S a).X 1
  let input : base := (1 : S) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => vectorR)
  let component : base ⟶ lifted := (KoszulComplex.familyBaseChangeComponentIso ℤ S a 1).hom
  let unlift : lifted ⟶ BS.X 1 :=
    (ModuleCat.uliftFunctorWithinIso.{0, 0, 0} S).hom.app (BS.X 1)
  have hcomponent : (KoszulComplex.familyBaseChangeIso ℤ S a).hom.f 1 = component :=
    KoszulComplex.familyBaseChangeIso_hom_f ℤ S a 1
  have hmaps : (KoszulComplex.familyBaseChangeUnliftIso ℤ S a).hom.f 1 =
      component ≫ unlift := by
    change (KoszulComplex.familyBaseChangeIso ℤ S a).hom.f 1 ≫
      (unlift ≫ 𝟙 (BS.X 1)) = component ≫ unlift
    exact (congrArg (fun f => (KoszulComplex.familyBaseChangeIso ℤ S a).hom.f 1 ≫ f)
      (Category.comp_id unlift)).trans (congrArg (fun f => f ≫ unlift) hcomponent)
  have hread : component.hom input = ULift.up wedgeS := by
    change (KoszulComplex.familyBaseChangeComponentIso ℤ S a 1).hom.hom input = ULift.up wedgeS
    unfold KoszulComplex.familyBaseChangeComponentIso
    change KoszulComplex.familyBaseChangeComponentEquiv ℤ S (I := Fin 1) 1
      ((1 : S) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ => vectorR)) = ULift.up wedgeS
    rw [KoszulComplex.familyBaseChangeComponentEquiv_apply_tmul_ιMulti, one_smul]
    apply congrArg ULift.up
    change _ = exteriorPower.ιMulti S 1 (fun _ => vectorS)
    apply congrArg (exteriorPower.ιMulti S 1)
    funext k i
    fin_cases i
    simp [vectorR, vectorS]
  have hunlift : unlift.hom (ULift.up wedgeS) = wedgeS :=
    ModuleCat.uliftFunctorWithinIso_hom_up S (BS.X 1) wedgeS
  have heval := congrArg (fun f : base ⟶ BS.X 1 => f.hom input) hmaps
  exact heval.trans ((congrArg (fun v : lifted => unlift.hom v) hread).trans hunlift)

private abbrev next_one : (ComplexShape.down ℕ).next 1 = 0 :=
  (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
private abbrev prev_one : (ComplexShape.down ℕ).prev 1 = 2 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)

private def cycleLift : K.X 1 ⟶ K.cycles 1 :=
  K.liftCycles (𝟙 _) 0 next_one
    (by rw [tensor_d_succ_zero 0, CategoryTheory.Limits.comp_zero])
private theorem cycleLift_i : cycleLift ≫ K.iCycles 1 = 𝟙 (K.X 1) :=
  K.liftCycles_i _ _ _ _
private def classMap : K.X 1 ⟶ K.homology 1 := cycleLift ≫ K.homologyπ 1
private def sourceClass : K.homology 1 := classMap point

private theorem read_boundary :
    (T.sc 1).toCycles ≫ (T.iCycles 1 ≫ read) = 0 := by
  have hi : (T.sc 1).toCycles ≫ T.iCycles 1 = T.d ((ComplexShape.down ℕ).prev 1) 1 :=
    ShortComplex.toCycles_i (T.sc 1)
  have hz (j : ℕ) (h : j = 2) : T.d j 1 = 0 := by
    subst j
    exact restricted_d_succ_zero 1
  have hd := hi.trans (hz _ prev_one)
  exact (Category.assoc (T.sc 1).toCycles (T.iCycles 1) read).symm.trans
    ((congrArg (fun f : (T.sc 1).X₁ ⟶ T.X 1 => f ≫ read) hd).trans Limits.zero_comp)

private def homologyDecoder : T.homology 1 ⟶ scalarRestriction.obj (ModuleCat.of S S) :=
  (T.sc 1).descHomology (T.iCycles 1 ≫ read) read_boundary

private theorem mappedClass_decoder :
    classMap ≫ HomologicalComplex.homologyMap comparison.hom 1 ≫ homologyDecoder =
      comparison.hom.f 1 ≫ read := by
  let f : K ⟶ T := comparison.hom
  let hmap : K.homology 1 ⟶ T.homology 1 := HomologicalComplex.homologyMap f 1
  let cmap : K.cycles 1 ⟶ T.cycles 1 := HomologicalComplex.cyclesMap f 1
  let E : C := scalarRestriction.obj (ModuleCat.of S S)
  have hπ : K.homologyπ 1 ≫ hmap ≫ homologyDecoder =
      cmap ≫ T.homologyπ 1 ≫ homologyDecoder :=
    HomologicalComplex.homologyπ_naturality_assoc f 1 homologyDecoder
  have hdesc : T.homologyπ 1 ≫ homologyDecoder = T.iCycles 1 ≫ read :=
    ShortComplex.π_descHomology (T.sc 1) (T.iCycles 1 ≫ read) read_boundary
  have hi : cmap ≫ T.iCycles 1 ≫ read = K.iCycles 1 ≫ f.f 1 ≫ read :=
    HomologicalComplex.cyclesMap_i_assoc f 1 read
  have hcycle : cycleLift ≫ K.iCycles 1 ≫ f.f 1 ≫ read = f.f 1 ≫ read := by
    have h := congrArg (fun g : K.X 1 ⟶ K.X 1 => g ≫ f.f 1 ≫ read) cycleLift_i
    exact (Category.assoc cycleLift (K.iCycles 1) (f.f 1 ≫ read)).symm.trans
      (h.trans (Category.id_comp (f.f 1 ≫ read)))
  change (cycleLift ≫ K.homologyπ 1) ≫ hmap ≫ homologyDecoder = f.f 1 ≫ read
  exact (Category.assoc cycleLift (K.homologyπ 1) (hmap ≫ homologyDecoder)).trans
    ((congrArg (fun g : K.cycles 1 ⟶ E => cycleLift ≫ g) hπ).trans
      ((congrArg (fun g : T.cycles 1 ⟶ E => cycleLift ≫ cmap ≫ g) hdesc).trans
        ((congrArg (fun g : K.cycles 1 ⟶ E => cycleLift ≫ g) hi).trans hcycle)))

private abbrev nativeComputation :=
  KoszulComplex.regularFiniteFamilyTensorHomologyIsoTorQuotient ℤ a a_weaklyRegular N 1
private abbrev publicComparison :=
  KoszulComplex.regularFiniteFamilyTorIsoMappedHomology ℤ S a a_weaklyRegular 1
private abbrev restrictionHomology := KoszulComplex.restrictedComplexHomologyIso ℤ S BS 1

private def torClass :
    ((Tor C 1).obj N).obj
      (ModuleCat.of ℤ (ℤ ⧸ KoszulComplex.ideal ℤ (Fin 1 → ℤ)
        (KoszulComplex.familyFunctional ℤ a))) := nativeComputation.hom sourceClass

private def outputDecoder :
    scalarRestriction.obj (BS.homology 1) ⟶ scalarRestriction.obj (ModuleCat.of S S) :=
  restrictionHomology.inv ≫ homologyDecoder

private theorem publicComparison_decode :
    outputDecoder (publicComparison.hom torClass) = (1 : S) := by
  have h : nativeComputation.hom ≫ publicComparison.hom ≫ outputDecoder =
      HomologicalComplex.homologyMap comparison.hom 1 ≫ homologyDecoder := by
    change nativeComputation.hom ≫
        (nativeComputation.inv ≫ HomologicalComplex.homologyMap comparison.hom 1 ≫
          restrictionHomology.hom) ≫ (restrictionHomology.inv ≫ homologyDecoder) =
      HomologicalComplex.homologyMap comparison.hom 1 ≫ homologyDecoder
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h' := ConcreteCategory.congr_hom h sourceClass
  change outputDecoder (publicComparison.hom torClass) =
      homologyDecoder (HomologicalComplex.homologyMap comparison.hom 1 sourceClass) at h'
  have hv := ConcreteCategory.congr_hom mappedClass_decoder point
  change homologyDecoder (HomologicalComplex.homologyMap comparison.hom 1 sourceClass) =
      read (comparison.hom.f 1 point) at hv
  have hread : read (comparison.hom.f 1 point) = (1 : S) :=
    (congrArg (fun x : T.X 1 => read.hom x) comparison_point).trans read_wedge
  exact h'.trans (hv.trans hread)

private theorem publicComparison_image_nonzero : publicComparison.hom torClass ≠ 0 := by
  intro hzero
  have hz : outputDecoder (publicComparison.hom torClass) = (0 : S) :=
    (congrArg (fun x => outputDecoder.hom x) hzero).trans (map_zero outputDecoder.hom)
  exact (by decide : (0 : S) ≠ 1) (hz.symm.trans publicComparison_decode)

private theorem torClass_nonzero : torClass ≠ 0 := by
  intro hzero
  exact publicComparison_image_nonzero
    ((congrArg (fun x => publicComparison.hom.hom x) hzero).trans
      (map_zero publicComparison.hom.hom))

example : RingTheory.Sequence.IsWeaklyRegular ℤ (List.ofFn a) ∧
    ¬ Module.Flat ℤ S := ⟨a_weaklyRegular, coefficient_nonflat⟩

example : KoszulComplex.ideal ℤ (Fin 1 → ℤ) (KoszulComplex.familyFunctional ℤ a) =
    Ideal.span ({2} : Set ℤ) := by
  have hrange : Set.range a = ({2} : Set ℤ) := by
    change Set.range (fun _ : Fin 1 => (2 : ℤ)) = {2}
    exact Set.range_const
  exact (KoszulComplex.familyIdeal_eq_span ℤ a).trans (congrArg Ideal.span hrange)

example : K.d 1 0 = 0 ∧ T.d 2 1 = 0 ∧ comparison.hom.f 1 point = wedgeS :=
  ⟨tensor_d_succ_zero 0, restricted_d_succ_zero 1, comparison_point⟩

example : outputDecoder (publicComparison.hom torClass) = (1 : S) ∧
    torClass ≠ 0 ∧ publicComparison.hom torClass ≠ 0 :=
  ⟨publicComparison_decode, torClass_nonzero, publicComparison_image_nonzero⟩

end MathlibExtTest.KoszulTensorTorNonflatInteger

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.AcyclicResolutionSignedCorrection
public import MathlibExt.Algebra.Homology.ProjectiveResolutionAugment
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# A nonzero degree-one signed acyclic comparison

The two-term projective resolution ℤ —×3→ ℤ of ℤ/3 becomes a zero-differential complex after
tensoring with ℤ/3. The tensor of the residue one with the integer unit determines a nonzero
homology class in degree one. Its inverse image under the native projective comparison is a
nonzero element of L₁((ℤ/3) ⊗ℤ −)(ℤ/3).

On this same element the retained acyclic comparison has residue −1, while the naturally
corrected comparison and the native projective comparison have residue one. Projectivity,
augmentation exactness and termwise acyclicity are earned from the explicit resolution.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open scoped ZeroObject

namespace MathlibExtTest.AcyclicNormalizationZModThreePositive

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev M : C := ModuleCat.of ℤ (ZMod 3)
private abbrev F : C ⥤ C := tensorLeft M

private instance : F.Additive := by
  dsimp only [F]
  infer_instance

private instance : PreservesFiniteColimits F := by
  dsimp only [F]
  infer_instance

private def three : Z ⟶ Z := (3 : ℕ) • 𝟙 Z

private def reduction : Z ⟶ M :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

private instance three_mono : Mono three := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (fun x : ℤ => (3 : ℕ) • x)
  intro x y h
  simp only [nsmul_eq_mul] at h
  omega

private instance reduction_epi : Epi reduction := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (fun x : ℤ => (x : ZMod 3))
  exact ZMod.intCast_surjective

private theorem three_reduction_zero : three ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Int.castAddHom (ZMod 3)) ((3 : ℕ) • x) = 0
  refine ((Int.castAddHom (ZMod 3)).map_nsmul 3 x).trans ?_
  change (3 : ℕ) • (x : ZMod 3) = 0
  simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem three_reduction_exact :
    (ShortComplex.mk three reduction three_reduction_zero).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (x : ZMod 3) = 0 at hx
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx
  refine ⟨y, ?_⟩
  change (3 : ℕ) • y = x
  simpa only [nsmul_eq_mul] using hy.symm

private def term : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private def differential : (n : ℕ) → term (n + 1) ⟶ term n
  | 0 => three
  | 1 => 0
  | _ + 2 => 0

private def complex : ChainComplex C ℕ :=
  ChainComplex.of term differential (fun n => by
    cases n with
    | zero =>
        change (0 : term 2 ⟶ Z) ≫ three = 0
        exact zero_comp
    | succ n =>
        change (0 : term (n + 3) ⟶ term (n + 2)) ≫ differential (n + 1) = 0
        exact zero_comp)

private theorem complex_d (n : ℕ) :
    complex.d (n + 1) n = differential n := by
  change ChainComplex.of.d term differential (n + 1) n = differential n
  exact ChainComplex.of_d term differential n

private theorem complex_exact_succ (n : ℕ) : complex.ExactAt (n + 1) := by
  cases n with
  | zero =>
      rw [HomologicalComplex.exactAt_iff' complex 2 1 0 (by simp) (by simp)]
      let S := complex.sc' 2 1 0
      change S.Exact
      have hf : S.f = 0 := by
        change complex.d 2 1 = (0 : term 2 ⟶ Z)
        exact complex_d 1
      have hg : S.g = three := by
        change complex.d 1 0 = three
        exact complex_d 0
      haveI : Mono S.g := by
        rw [hg]
        exact three_mono
      exact (S.exact_iff_mono hf).2 inferInstance
  | succ n =>
      have hz : IsZero (complex.X (n + 2)) := by
        change IsZero (0 : C)
        exact isZero_zero C
      exact HomologicalComplex.ExactAt.of_isZero hz

private theorem complex_reduction_zero : complex.d 1 0 ≫ reduction = 0 := by
  have hd : (complex.d 1 0 : Z ⟶ Z) = three := complex_d 0
  exact (congrArg (fun f : Z ⟶ Z => f ≫ reduction) hd).trans three_reduction_zero

private theorem complex_reduction_exact :
    (ShortComplex.mk (complex.d 1 0) reduction complex_reduction_zero).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : reduction x = 0 := hx
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp three_reduction_exact x hx'
  refine ⟨y, ?_⟩
  have hd : (complex.d 1 0 : Z ⟶ Z) = three := complex_d 0
  exact (congrArg (fun f : Z ⟶ Z => f.hom y) hd).trans hy

private theorem augmented_acyclic :
    (complex.augment reduction complex_reduction_zero).Acyclic := by
  intro i
  rcases i with (_ | _ | n)
  · rw [HomologicalComplex.exactAt_iff'
      (complex.augment reduction complex_reduction_zero) 1 0 0 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_epi _ rfl).2
    change Epi reduction
    infer_instance
  · rw [HomologicalComplex.exactAt_iff'
      (complex.augment reduction complex_reduction_zero) 2 1 0 (by simp) (by simp)]
    change (ShortComplex.mk (complex.d 1 0) reduction complex_reduction_zero).Exact
    exact complex_reduction_exact
  · have h := complex_exact_succ n
    rw [HomologicalComplex.exactAt_iff' complex (n + 2) (n + 1) n
      (by simp) (by simp)] at h
    rw [HomologicalComplex.exactAt_iff'
      (complex.augment reduction complex_reduction_zero)
      (n + 3) (n + 2) (n + 1) (by simp) (by simp)]
    change (ShortComplex.mk (complex.d (n + 2) (n + 1))
      (complex.d (n + 1) n) _).Exact at h ⊢
    exact h

private theorem projective_term (n : ℕ) : Projective (complex.X n) := by
  rcases n with (_ | _ | n)
  · change Projective Z
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)
  · change Projective Z
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)
  · change Projective (0 : C)
    infer_instance

private def P : ProjectiveResolution M where
  complex := complex
  projective := projective_term
  hasHomology _ := inferInstance
  π := (ChainComplex.toSingle₀Equiv complex M).symm
    ⟨reduction, complex_reduction_zero⟩
  quasiIso := ChainComplex.quasiIso_toSingle₀_of_augment_acyclic
    complex M reduction complex_reduction_zero augmented_acyclic

private theorem coefficient_three_zero : (3 : ℕ) • (𝟙 M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℕ) • x = 0
  simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem tensor_three_zero : F.map three = 0 := by
  change F.map ((3 : ℕ) • 𝟙 Z) = 0
  have hmap : F.map ((3 : ℕ) • 𝟙 Z) = (3 : ℕ) • F.map (𝟙 Z) := F.map_nsmul
  have hid : F.map (𝟙 Z) = 𝟙 (F.obj Z) := F.map_id Z
  have hscalar : F.map ((3 : ℕ) • 𝟙 Z) = (3 : ℕ) • 𝟙 (F.obj Z) :=
    hmap.trans (congrArg (fun f : F.obj Z ⟶ F.obj Z => (3 : ℕ) • f) hid)
  refine hscalar.trans ?_
  let e : F.obj Z ≅ M := ρ_ M
  apply (cancel_mono e.hom).1
  simp only [zero_comp]
  have h : ((3 : ℕ) • (𝟙 (F.obj Z))) ≫ e.hom = e.hom ≫ ((3 : ℕ) • (𝟙 M)) := by
    simp only [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
  exact h.trans (by rw [coefficient_three_zero, comp_zero])

private abbrev K : ChainComplex C ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

private theorem mapped_d_zero (i j : ℕ) : K.d i j = 0 := by
  change F.map (complex.d i j) = 0
  cases i with
  | zero =>
      rw [complex.shape 0 j (by simp only [ComplexShape.down_Rel] <;> omega),
        Functor.map_zero]
  | succ i =>
      cases i with
      | zero =>
          cases j with
          | zero =>
              have hd : (complex.d 1 0 : Z ⟶ Z) = three := complex_d 0
              exact (congrArg (fun f : Z ⟶ Z => F.map f) hd).trans tensor_three_zero
          | succ j =>
              rw [complex.shape 1 (j + 1) (by simp only [ComplexShape.down_Rel] <;> omega),
                Functor.map_zero]
      | succ i =>
          have hz : IsZero (complex.X (i + 2)) := by
            change IsZero (0 : C)
            exact isZero_zero C
          have hd : complex.d (i + 2) j = 0 := hz.eq_of_src _ _
          rw [hd, Functor.map_zero]

private def coordinate : K.homology 1 ≅ M :=
  HomologicalComplex.zeroDifferentialHomologyIso K 1 mapped_d_zero ≪≫ (ρ_ M)

private def tensorUnit : K.X 1 := (ρ_ M).inv.hom (1 : ZMod 3)

private def homologyUnit : K.homology 1 :=
  (HomologicalComplex.zeroDifferentialClassMap K 1 mapped_d_zero).hom tensorUnit

private theorem homology_unit_value : coordinate.hom.hom homologyUnit = (1 : ZMod 3) := by
  let e : K.X 1 ≅ M := ρ_ M
  have h : HomologicalComplex.zeroDifferentialClassMap K 1 mapped_d_zero ≫
      coordinate.hom = e.hom := by
    change HomologicalComplex.zeroDifferentialClassMap K 1 mapped_d_zero ≫
      (HomologicalComplex.zeroDifferentialHomologyIso K 1 mapped_d_zero).hom ≫ e.hom = e.hom
    exact (HomologicalComplex.zeroDifferentialClassMap_homologyIso_assoc
      K 1 mapped_d_zero e.hom).trans (Category.id_comp e.hom)
  have hv := congrArg (fun f : K.X 1 ⟶ M => f.hom tensorUnit) h
  exact hv.trans (ModuleCat.hom_inv_apply e (1 : ZMod 3))

private theorem homology_unit_nonzero : homologyUnit ≠ 0 := by
  intro h
  have hv : coordinate.hom.hom homologyUnit = 0 :=
    (congrArg coordinate.hom.hom h).trans coordinate.hom.hom.map_zero
  exact (by decide : (1 : ZMod 3) ≠ 0) (homology_unit_value.symm.trans hv)

private def hP : ∀ q n : ℕ, IsZero ((F.leftDerived (n + 1)).obj (P.complex.X q)) :=
  ProjectiveResolution.normalizationProjectiveTerms_acyclic P F

private def projectiveComparison := P.isoLeftDerivedObj F 1
private def derivedUnit := projectiveComparison.inv.hom homologyUnit
private def raw := F.leftDerivedObjIsoHomologyOfAcyclicResolution P.complex P.π hP 1
private def corrected := ProjectiveResolution.normalizedAcyclicProjectiveComparison P F hP 1

private theorem projective_value :
    coordinate.hom.hom (projectiveComparison.hom.hom derivedUnit) = (1 : ZMod 3) :=
  (congrArg coordinate.hom.hom
    (ModuleCat.hom_inv_apply projectiveComparison homologyUnit)).trans homology_unit_value

private theorem derived_unit_nonzero : derivedUnit ≠ 0 := by
  intro h
  have hu : projectiveComparison.hom.hom derivedUnit = homologyUnit :=
    ModuleCat.hom_inv_apply projectiveComparison homologyUnit
  have hz : projectiveComparison.hom.hom derivedUnit = 0 :=
    (congrArg projectiveComparison.hom.hom h).trans projectiveComparison.hom.hom.map_zero
  exact homology_unit_nonzero (hu.symm.trans hz)

private theorem raw_hom : raw.hom = -projectiveComparison.hom := by
  change (F.leftDerivedObjIsoHomologyOfAcyclicResolution P.complex P.π hP 1).hom =
    -(P.isoLeftDerivedObj F 1).hom
  exact ProjectiveResolution.normalizationAcyclicProjective_one P F hP

private theorem raw_value :
    coordinate.hom.hom (raw.hom.hom derivedUnit) = (-1 : ZMod 3) := by
  have h : raw.hom ≫ coordinate.hom = -(projectiveComparison.hom ≫ coordinate.hom) := by
    rw [raw_hom, neg_comp]
  have hv := congrArg (fun f : (F.leftDerived 1).obj M ⟶ M => f.hom derivedUnit) h
  change coordinate.hom.hom (raw.hom.hom derivedUnit) =
    -(coordinate.hom.hom (projectiveComparison.hom.hom derivedUnit)) at hv
  exact hv.trans (congrArg Neg.neg projective_value)

private theorem corrected_value :
    coordinate.hom.hom (corrected.hom.hom derivedUnit) = (1 : ZMod 3) := by
  have h : corrected.hom = projectiveComparison.hom :=
    ProjectiveResolution.normalizedAcyclicProjectiveComparison_hom P F hP 1
  exact (congrArg (fun f : (F.leftDerived 1).obj M ⟶ K.homology 1 =>
    coordinate.hom.hom (f.hom derivedUnit)) h).trans projective_value

-- The original differential is nonzero, although its image under tensoring vanishes.
example : complex.d 1 0 ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  rw [complex_d] at hv
  change (3 : ℕ) • (1 : ℤ) = 0 at hv
  norm_num at hv

example : P.π.f 0 = reduction := by
  change ((ChainComplex.toSingle₀Equiv complex M).symm
    ⟨reduction, complex_reduction_zero⟩).f 0 = reduction
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := complex) (X := M)
    reduction complex_reduction_zero

example : K.d 1 0 = 0 := mapped_d_zero 1 0

example : coordinate.hom.hom homologyUnit = (1 : ZMod 3) := homology_unit_value

example : homologyUnit ≠ 0 := homology_unit_nonzero

example : derivedUnit ≠ 0 := derived_unit_nonzero

example :
    coordinate.hom.hom (projectiveComparison.hom.hom derivedUnit) = (1 : ZMod 3) :=
  projective_value

example : coordinate.hom.hom (raw.hom.hom derivedUnit) = (-1 : ZMod 3) := raw_value

example : coordinate.hom.hom (raw.hom.hom derivedUnit) = (2 : ZMod 3) := by
  rw [raw_value]
  decide

example : coordinate.hom.hom (corrected.hom.hom derivedUnit) = (1 : ZMod 3) :=
  corrected_value

example : raw.hom ≠ corrected.hom := by
  intro h
  have hv := congrArg (fun f : (F.leftDerived 1).obj M ⟶ K.homology 1 =>
    coordinate.hom.hom (f.hom derivedUnit)) h
  exact (by decide : (-1 : ZMod 3) ≠ 1)
    (raw_value.symm.trans (hv.trans corrected_value))

example : raw.hom.hom derivedUnit ≠ 0 := by
  intro h
  have hv := (congrArg coordinate.hom.hom h).trans coordinate.hom.hom.map_zero
  exact (by decide : (-1 : ZMod 3) ≠ 0) (raw_value.symm.trans hv)

example : corrected.hom.hom derivedUnit ≠ 0 := by
  intro h
  have hv := (congrArg coordinate.hom.hom h).trans coordinate.hom.hom.map_zero
  exact (by decide : (1 : ZMod 3) ≠ 0) (corrected_value.symm.trans hv)

example : ∀ q n : ℕ, IsZero ((F.leftDerived (n + 1)).obj (P.complex.X q)) := hP

end MathlibExtTest.AcyclicNormalizationZModThreePositive

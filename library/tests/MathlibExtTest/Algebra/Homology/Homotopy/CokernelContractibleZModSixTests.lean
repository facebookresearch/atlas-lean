/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Homotopy.CokernelMap
public import MathlibExt.Algebra.Homology.ShortComplex.CokernelCompHomology
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A nonzero contractible cokernel over ZMod 6

The original two-term complex has identity differential. Its identity-to-zero
homotopy is compatible with multiplication by two. The native cokernel has
nonzero elements in both degrees, and the descended homotopy carries the
original projected unit in degree zero to the projected unit in degree one.
The homotopy equation contracts this nonzero quotient complex, so its homology
vanishes. The unit classes and all component formulas precede any quotient
decoder or homology comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace CokernelContractibleZModSix

abbrev R := ZMod 6
abbrev M : ModuleCat R := ModuleCat.of R R

def rawUnit : R := 1

abbrev term : ℕ → ModuleCat R
  | 0 => M
  | 1 => M
  | _ + 2 => 0

def differential : ∀ n : ℕ, term (n + 1) ⟶ term n
  | 0 => 𝟙 M
  | _ + 1 => 0

theorem differential_comp (n : ℕ) : differential (n + 1) ≫ differential n = 0 := by
  change 0 ≫ differential n = 0
  exact zero_comp

abbrev K : ChainComplex (ModuleCat R) ℕ := ChainComplex.of term differential differential_comp

private lemma original_differential_one_zero : K.d 1 0 = 𝟙 M := by
  change ChainComplex.of.d term differential (0 + 1) 0 = differential 0
  exact ChainComplex.of_d term differential 0

def contractionHom : ∀ i j : ℕ, K.X i ⟶ K.X j
  | 0, 1 => 𝟙 M
  | _, _ => 0

/-- The original identity differential gives the contraction before taking a cokernel. -/
def contraction : Homotopy (𝟙 K) 0 where
  hom := contractionHom
  zero i j hij := by
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => exact (hij (by simp)).elim
        | succ j => rfl
    | succ i => rfl
  comm i := by
    cases i with
    | zero =>
      rw [HomologicalComplex.id_f, HomologicalComplex.zero_f,
        Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      change (𝟙 M : M ⟶ M) = 0 + (𝟙 M ≫ K.d 1 0) + 0
      rw [original_differential_one_zero]
      simp only [Category.id_comp, zero_add, add_zero]
    | succ i =>
      cases i with
      | zero =>
        rw [HomologicalComplex.id_f, HomologicalComplex.zero_f,
          Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
        change (𝟙 M : M ⟶ M) = (K.d 1 0 ≫ 𝟙 M) +
          ((0 : M ⟶ (0 : ModuleCat R)) ≫ K.d 2 1) + 0
        rw [original_differential_one_zero]
        simp only [Category.comp_id, zero_comp, add_zero]
      | succ i => exact (isZero_zero (ModuleCat R)).eq_of_src _ _

def scalarTwo : K ⟶ K := 2 • 𝟙 K

theorem scalarTwo_f (i : ℕ) : scalarTwo.f i = 2 • 𝟙 (K.X i) := by
  simp only [scalarTwo, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]

theorem scalarTwo_contraction_compat (i j : ℕ) :
    scalarTwo.f i ≫ contraction.hom i j = contraction.hom i j ≫ scalarTwo.f j := by
  simp only [scalarTwo_f, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

abbrev Q : ChainComplex (ModuleCat R) ℕ := cokernel scalarTwo

def unitClassZero : Q.X 0 := ((cokernel.π scalarTwo).f 0).hom rawUnit
def unitClassOne : Q.X 1 := ((cokernel.π scalarTwo).f 1).hom rawUnit

private theorem projected_ne_zero (i : ℕ) (x : K.X i)
    (hnot : ∀ y : K.X i, (scalarTwo.f i).hom y ≠ x) :
    ((cokernel.π scalarTwo).f i).hom x ≠ 0 := by
  intro hz
  have he := ((ShortComplex.cokernelSequence_exact scalarTwo).map
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) i)).moduleCat_range_eq_ker
  change LinearMap.range (scalarTwo.f i).hom =
    LinearMap.ker ((cokernel.π scalarTwo).f i).hom at he
  have hm : x ∈ LinearMap.ker ((cokernel.π scalarTwo).f i).hom := hz
  rw [← he] at hm
  obtain ⟨y, hy⟩ := hm
  exact hnot y hy

theorem unitClassZero_ne_zero : unitClassZero ≠ 0 := by
  apply projected_ne_zero 0 rawUnit
  intro x hx
  change R at x
  rw [scalarTwo_f] at hx
  change (2 : ℕ) • x = (1 : R) at hx
  exact (by decide : ∀ y : R, (2 : ℕ) • y ≠ (1 : R)) x hx

theorem unitClassOne_ne_zero : unitClassOne ≠ 0 := by
  apply projected_ne_zero 1 rawUnit
  intro x hx
  change R at x
  rw [scalarTwo_f] at hx
  change (2 : ℕ) • x = (1 : R) at hx
  exact (by decide : ∀ y : R, (2 : ℕ) • y ≠ (1 : R)) x hx

theorem id_square : scalarTwo ≫ 𝟙 K = 𝟙 K ≫ scalarTwo := by simp
theorem zero_square : scalarTwo ≫ 0 = 0 ≫ scalarTwo := by simp

/-- The canonical generic construction supplies the homotopy on the actual cokernel maps. -/
def descendedContraction : Homotopy
    (cokernel.map scalarTwo scalarTwo (𝟙 K) (𝟙 K) id_square)
    (cokernel.map scalarTwo scalarTwo 0 0 zero_square) :=
  Homotopy.cokernelMapHomotopyOfCompatible scalarTwo scalarTwo id_square zero_square
    contraction contraction scalarTwo_contraction_compat

theorem descendedContraction_projection (i j : ℕ) :
    (cokernel.π scalarTwo).f i ≫ descendedContraction.hom i j =
      contraction.hom i j ≫ (cokernel.π scalarTwo).f j := by
  let hzero : ∀ i j, scalarTwo.f i ≫ contraction.hom i j ≫
      (cokernel.π scalarTwo).f j = 0 := by
    intro i j
    have hπ : scalarTwo.f j ≫ (cokernel.π scalarTwo).f j = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom (cokernel.condition scalarTwo) j
    rw [← Category.assoc, scalarTwo_contraction_compat, Category.assoc, hπ, comp_zero]
  exact Homotopy.cokernelMapHomotopy_π scalarTwo scalarTwo id_square zero_square
    contraction hzero i j

theorem descended_component_unit :
    (show Q.X 0 ⟶ Q.X 1 from descendedContraction.hom 0 1).hom unitClassZero =
      unitClassOne := by
  have h := ConcreteCategory.congr_hom (descendedContraction_projection 0 1) rawUnit
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, contraction, contractionHom,
    ModuleCat.hom_id, LinearMap.id_apply, unitClassZero, unitClassOne] using h

theorem quotient_differential_unit : (Q.d 1 0).hom unitClassOne = unitClassZero := by
  have hcomm : (cokernel.π scalarTwo).f 1 ≫ Q.d 1 0 =
      (cokernel.π scalarTwo).f 0 := by
    have h := (cokernel.π scalarTwo).comm 1 0
    change (cokernel.π scalarTwo).f 1 ≫ Q.d 1 0 =
      K.d 1 0 ≫ (cokernel.π scalarTwo).f 0 at h
    rw [original_differential_one_zero, Category.id_comp] at h
    exact h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, unitClassZero, unitClassOne] using
    ConcreteCategory.congr_hom hcomm rawUnit

/-- This is the equation of the constructed homotopy, evaluated on the original unit class. -/
theorem native_homotopy_comm_unit :
    (Q.d 1 0).hom ((descendedContraction.hom 0 1).hom unitClassZero) = unitClassZero := by
  have hid :
      (cokernel.map scalarTwo scalarTwo (𝟙 K) (𝟙 K) id_square).f 0 = 𝟙 (Q.X 0) := by
    rw [cokernel.map_id, HomologicalComplex.id_f]
  have hz :
      (cokernel.map scalarTwo scalarTwo 0 0 zero_square).f 0 = 0 := by
    rw [cokernel.map_zero, HomologicalComplex.zero_f]
  have hc :
      (cokernel.map scalarTwo scalarTwo (𝟙 K) (𝟙 K) id_square).f 0 =
        descendedContraction.hom 0 1 ≫ Q.d 1 0 +
          (cokernel.map scalarTwo scalarTwo 0 0 zero_square).f 0 := by
    simpa only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
      zero_add] using descendedContraction.comm 0
  have h : 𝟙 (Q.X 0) = descendedContraction.hom 0 1 ≫ Q.d 1 0 := by
    calc
      𝟙 (Q.X 0) =
          (cokernel.map scalarTwo scalarTwo (𝟙 K) (𝟙 K) id_square).f 0 := hid.symm
      _ = descendedContraction.hom 0 1 ≫ Q.d 1 0 +
          (cokernel.map scalarTwo scalarTwo 0 0 zero_square).f 0 := hc
      _ = descendedContraction.hom 0 1 ≫ Q.d 1 0 := by rw [hz, add_zero]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using (ConcreteCategory.congr_hom h unitClassZero).symm

theorem homology_isZero (n : ℕ) : IsZero (Q.homology n) := by
  have h := descendedContraction.homologyMap_eq n
  rw [cokernel.map_id, cokernel.map_zero] at h
  have hid : 𝟙 (Q.homology n) = 0 := by simpa using h
  exact (IsZero.iff_id_eq_zero _).2 hid

example : (K.d 1 0).hom rawUnit = rawUnit := by
  rw [original_differential_one_zero, ModuleCat.hom_id, LinearMap.id_apply]

example : unitClassZero ≠ 0 := unitClassZero_ne_zero
example : unitClassOne ≠ 0 := unitClassOne_ne_zero

example : (descendedContraction.hom 0 1).hom unitClassZero = unitClassOne :=
  descended_component_unit

example : descendedContraction.hom 0 1 ≠ 0 := by
  intro h
  have hz := descended_component_unit
  rw [h] at hz
  have : unitClassOne = 0 := by
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hz.symm
  exact unitClassOne_ne_zero this

example :
    (Q.d 1 0).hom ((descendedContraction.hom 0 1).hom unitClassZero) = unitClassZero :=
  native_homotopy_comm_unit

example : IsZero (Q.homology 0) := homology_isZero 0
example : IsZero (Q.homology 1) := homology_isZero 1

namespace CompositeCokernelBoundary

private abbrev A := (ChainComplex.single₀ (ModuleCat R)).obj M
private def zeroArrow : (0 : ChainComplex (ModuleCat R) ℕ) ⟶ A := 0

private def inclusion : A ⟶ K :=
  HomologicalComplex.mkHomFromSingle (𝟙 M : M ⟶ K.X 0) (by
    intro j hj
    have : j + 1 = 0 := hj
    omega)

private def singleZeroChart : A.X 0 ≅ M :=
  HomologicalComplex.singleObjXSelf (.down ℕ) 0 M

private lemma inclusion_zero :
    inclusion.f 0 = singleZeroChart.hom := by
  rw [inclusion, HomologicalComplex.mkHomFromSingle_f, Category.comp_id]
  rfl

private lemma inclusion_mono_component (n : ℕ) : Mono (inclusion.f n) := by
  by_cases hn : n = 0
  · subst n
    rw [inclusion_zero]
    infer_instance
  · have h : IsZero (A.X n) :=
      HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 M n hn
    have hf :
        inclusion.f n = h.isoZero.hom ≫ (0 : (0 : ModuleCat R) ⟶ K.X n) :=
      h.eq_of_src _ _
    rw [hf]
    infer_instance

private instance : Mono inclusion := by
  exact HomologicalComplex.mono_of_mono_f inclusion inclusion_mono_component

private abbrev pair := ComposableArrows.mk₂ zeroArrow inclusion

private def monoPair :
    (CategoryTheory.ShortComplex.secondMapMonomorphisms
      (C := ModuleCat R) (c := .down ℕ)).FullSubcategory :=
  ⟨pair, by
    change Mono inclusion
    infer_instance⟩

private abbrev S :=
  (CategoryTheory.ShortComplex.cokernelCompMonoFunctor
    (C := ModuleCat R) (c := .down ℕ)).obj monoPair

private lemma shortExact : S.ShortExact :=
  CategoryTheory.ShortComplex.cokernelCompMonoFunctor_shortExact monoPair

private def q01 : A ⟶ S.X₁ := cokernel.π zeroArrow
private def q02 : K ⟶ S.X₂ := cokernel.π (zeroArrow ≫ inclusion)
private def q12 : K ⟶ S.X₃ := cokernel.π inclusion

private lemma q01_f :
    q01 ≫ S.f = inclusion ≫ q02 := by
  exact CategoryTheory.ShortComplex.cokernelCompFunctor_obj_f pair

private lemma q02_g : q02 ≫ S.g = q12 := by
  exact CategoryTheory.ShortComplex.cokernelCompFunctor_obj_g pair

private def decode01 : S.X₁ ⟶ A :=
  cokernel.desc zeroArrow (𝟙 A) (by simp [zeroArrow])

private lemma q01_decode : q01 ≫ decode01 = 𝟙 A := by
  exact cokernel.π_desc _ _ _

private lemma differential_one_zero : K.d 1 0 = 𝟙 M := by
  exact original_differential_one_zero

private lemma q12_zero_component : q12.f 0 = 0 := by
  haveI : IsIso (inclusion.f 0) := by
    rw [inclusion_zero]
    infer_instance
  have h : inclusion.f 0 ≫ q12.f 0 = 0 := by
    change inclusion.f 0 ≫ (cokernel.π inclusion).f 0 = 0
    exact HomologicalComplex.congr_hom (cokernel.condition inclusion) 0
  rw [← cancel_epi (inclusion.f 0)]
  simpa only [comp_zero] using h

private def x₁ : M ⟶ S.X₁.X 0 := singleZeroChart.inv ≫ q01.f 0
private def x₂ : M ⟶ S.X₂.X 1 := q02.f 1
private def x₃ : M ⟶ S.X₃.X 1 := q12.f 1

private lemma x₃_cycle : x₃ ≫ S.X₃.d 1 0 = 0 := by
  rw [x₃, q12.comm 1 0, differential_one_zero, Category.id_comp, q12_zero_component]

private lemma lift_middle : x₂ ≫ S.g.f 1 = x₃ := by
  exact congrArg (fun f : K ⟶ S.X₃ => f.f 1) q02_g

private lemma lift_boundary : x₁ ≫ S.f.f 0 = x₂ ≫ S.X₂.d 1 0 := by
  have hf : q01.f 0 ≫ S.f.f 0 = inclusion.f 0 ≫ q02.f 0 :=
    congrArg (fun f : A ⟶ S.X₂ => f.f 0) q01_f
  calc
    x₁ ≫ S.f.f 0 = singleZeroChart.inv ≫ q01.f 0 ≫ S.f.f 0 := by
      rw [x₁, Category.assoc]
    _ = singleZeroChart.inv ≫ inclusion.f 0 ≫ q02.f 0 := by rw [hf]
    _ = q02.f 0 := by rw [inclusion_zero, Iso.inv_hom_id_assoc]
    _ = K.d 1 0 ≫ q02.f 0 := by rw [differential_one_zero, Category.id_comp]
    _ = x₂ ≫ S.X₂.d 1 0 := by rw [x₂, q02.comm 1 0]

private lemma x₁_cycle : x₁ ≫ S.X₁.d 0 0 = 0 := by
  rw [S.X₁.shape 0 0 (by decide), comp_zero]

private def inputClass : M ⟶ S.X₃.homology 1 :=
  S.X₃.liftCycles x₃ 0 (by simp) x₃_cycle ≫ S.X₃.homologyπ 1

private def outputClass : M ⟶ S.X₁.homology 0 :=
  S.X₁.liftCycles x₁ 0 (by simp) x₁_cycle ≫ S.X₁.homologyπ 0

private abbrev connecting :=
  HomologicalComplex.HomologySequence.cokernelCompδ monoPair 1 0 (by decide)

private lemma connecting_unit : inputClass ≫ connecting = outputClass := by
  have hδ : S.X₃.liftCycles x₃ 0 (by simp) x₃_cycle ≫ S.X₃.homologyπ 1 ≫
      shortExact.δ 1 0 (by decide) =
      S.X₁.liftCycles x₁ 0 (by simp) x₁_cycle ≫ S.X₁.homologyπ 0 :=
    shortExact.δ_eq 1 0 (by decide) x₃ x₃_cycle x₂ lift_middle
      x₁ lift_boundary 0 (by simp)
  change (S.X₃.liftCycles x₃ 0 (by simp) x₃_cycle ≫ S.X₃.homologyπ 1) ≫
      shortExact.δ 1 0 (by decide) =
      S.X₁.liftCycles x₁ 0 (by simp) x₁_cycle ≫ S.X₁.homologyπ 0
  exact Eq.trans (α := M ⟶ S.X₁.homology 0)
    (Category.assoc (S.X₃.liftCycles x₃ 0 (by simp) x₃_cycle)
      (S.X₃.homologyπ 1) (shortExact.δ 1 0 (by decide))) hδ

private def outputDetector : S.X₁.homology 0 ⟶ M :=
  homologyMap decode01 0 ≫
    (HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 M).hom

private lemma output_detector : outputClass ≫ outputDetector = 𝟙 M := by
  have hd : q01.f 0 ≫ decode01.f 0 = 𝟙 (A.X 0) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f : A ⟶ A => f.f 0) q01_decode
  have hd_post :
      q01.f 0 ≫ decode01.f 0 ≫ singleZeroChart.hom = singleZeroChart.hom := by
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (fun f : A.X 0 ⟶ A.X 0 => f ≫ singleZeroChart.hom) hd
  calc
    outputClass ≫ outputDetector =
        x₁ ≫ decode01.f 0 ≫ singleZeroChart.hom := by
      dsimp only [outputClass, outputDetector]
      simp only [Category.assoc]
      rw [HomologicalComplex.homologyπ_naturality_assoc,
        HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
        HomologicalComplex.singleObjCyclesSelfIso_hom,
        HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.liftCycles_i_assoc]
      rfl
    _ = singleZeroChart.inv ≫ singleZeroChart.hom := by
      simp only [x₁, Category.assoc]
      rw [hd_post]
    _ = 𝟙 M := singleZeroChart.inv_hom_id

private def connectingValue : R :=
  outputDetector.hom (connecting.hom (inputClass.hom 1))

private lemma connecting_value_one : connectingValue = 1 := by
  have h : inputClass ≫ connecting ≫ outputDetector = 𝟙 M := by
    rw [← Category.assoc, connecting_unit, output_detector]
  exact ConcreteCategory.congr_hom h (1 : R)

/-- The actual composite-cokernel connecting map sends the projected degree-one
unit to the degree-zero unit; its detector reads the positive scalar 1. -/
example : connectingValue = (1 : R) := connecting_value_one

/-- Zero and the negative connecting component give different unit reader values
over ZMod 6. This detects both a zero replacement and a wrong sign. -/
example : connectingValue ≠ 0 ∧ connectingValue ≠ (-1 : R) := by
  rw [connecting_value_one]
  exact ⟨by decide, by decide⟩

/-- The connecting map itself is nonzero, as witnessed by the actual unit reader. -/
example : connecting ≠ 0 := by
  intro hzero
  have h := connecting_value_one
  rw [connectingValue, hzero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h
  exact (by decide : (0 : R) ≠ 1) h

/-- The functorial connecting component has the same positive unit value. -/
example :
    outputDetector.hom
      (((HomologicalComplex.HomologySequence.cokernelCompδNatTrans
        (C := ModuleCat R) (c := .down ℕ) 1 0 (by decide)).app monoPair).hom
          (inputClass.hom 1)) = (1 : R) := by
  rw [HomologicalComplex.HomologySequence.cokernelCompδNatTrans_app]
  exact connecting_value_one

end CompositeCokernelBoundary

end CokernelContractibleZModSix

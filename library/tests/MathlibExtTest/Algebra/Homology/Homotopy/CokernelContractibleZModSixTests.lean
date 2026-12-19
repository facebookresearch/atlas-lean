/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Homotopy.CokernelMap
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

def term : ℕ → ModuleCat R
  | 0 => M
  | 1 => M
  | _ + 2 => 0

def differential : ∀ n : ℕ, term (n + 1) ⟶ term n
  | 0 => 𝟙 M
  | _ + 1 => 0

theorem differential_comp (n : ℕ) : differential (n + 1) ≫ differential n = 0 := by
  change 0 ≫ differential n = 0
  exact zero_comp

def K : ChainComplex (ModuleCat R) ℕ := ChainComplex.of term differential differential_comp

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
      simp [HomologicalComplex.id_f, HomologicalComplex.zero_f,
        Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
        contractionHom, K, differential]
    | succ i =>
      cases i with
      | zero =>
        simp [HomologicalComplex.id_f, HomologicalComplex.zero_f,
          Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
          contractionHom, K, differential]
      | succ i => exact (isZero_zero (ModuleCat R)).eq_of_src _ _

def scalarTwo : K ⟶ K := 2 • 𝟙 K

theorem scalarTwo_f (i : ℕ) : scalarTwo.f i = 2 • 𝟙 (K.X i) := by
  simp only [scalarTwo, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]

theorem scalarTwo_contraction_compat (i j : ℕ) :
    scalarTwo.f i ≫ contraction.hom i j = contraction.hom i j ≫ scalarTwo.f j := by
  simp only [scalarTwo_f, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

def Q : ChainComplex (ModuleCat R) ℕ := cokernel scalarTwo

def unitClassZero : Q.X 0 := ((cokernel.π scalarTwo).f 0).hom rawUnit
def unitClassOne : Q.X 1 := ((cokernel.π scalarTwo).f 1).hom rawUnit

private theorem projected_ne_zero (i : ℕ) (x : K.X i)
    (hnot : ∀ y : K.X i, (scalarTwo.f i).hom y ≠ x) :
    ((cokernel.π scalarTwo).f i).hom x ≠ 0 := by
  intro hz
  have he := ((ShortComplex.cokernelSequence_exact scalarTwo).map
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) i)).moduleCat_range_eq_ker
  have hm : x ∈ LinearMap.ker ((cokernel.π scalarTwo).f i).hom := hz
  rw [← he] at hm
  obtain ⟨y, hy⟩ := hm
  exact hnot y hy

theorem unitClassZero_ne_zero : unitClassZero ≠ 0 := by
  apply projected_ne_zero 0 rawUnit
  intro x hx
  rw [scalarTwo_f] at hx
  change (2 : ℕ) • x = 1 at hx
  fin_cases x <;> norm_num at hx

theorem unitClassOne_ne_zero : unitClassOne ≠ 0 := by
  apply projected_ne_zero 1 rawUnit
  intro x hx
  rw [scalarTwo_f] at hx
  change (2 : ℕ) • x = 1 at hx
  fin_cases x <;> norm_num at hx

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
    (descendedContraction.hom 0 1).hom unitClassZero = unitClassOne := by
  have h := ConcreteCategory.congr_hom (descendedContraction_projection 0 1) rawUnit
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, contraction, contractionHom,
    ModuleCat.hom_id, LinearMap.id_apply, unitClassZero, unitClassOne] using h

theorem quotient_differential_unit : (Q.d 1 0).hom unitClassOne = unitClassZero := by
  have h := ConcreteCategory.congr_hom ((cokernel.π scalarTwo).comm 1 0) rawUnit
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, K, ChainComplex.of_d,
    differential, ModuleCat.hom_id, LinearMap.id_apply, unitClassZero, unitClassOne] using h

/-- This is the equation of the constructed homotopy, evaluated on the original unit class. -/
theorem native_homotopy_comm_unit :
    (Q.d 1 0).hom ((descendedContraction.hom 0 1).hom unitClassZero) = unitClassZero := by
  have h := descendedContraction.comm 0
  rw [cokernel.map_id, HomologicalComplex.id_f,
    cokernel.map_zero, HomologicalComplex.zero_f] at h
  simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
    zero_add, add_zero] at h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using (ConcreteCategory.congr_hom h unitClassZero).symm

theorem homology_isZero (n : ℕ) : IsZero (Q.homology n) := by
  have h := descendedContraction.homologyMap_eq n
  rw [cokernel.map_id, cokernel.map_zero] at h
  have hid : 𝟙 (Q.homology n) = 0 := by simpa using h
  exact (IsZero.iff_id_eq_zero _).2 hid

example : (K.d 1 0).hom rawUnit = rawUnit := by
  simp only [K, ChainComplex.of_d, differential, ModuleCat.hom_id, LinearMap.id_apply]

example : unitClassZero ≠ 0 := unitClassZero_ne_zero
example : unitClassOne ≠ 0 := unitClassOne_ne_zero

example : (descendedContraction.hom 0 1).hom unitClassZero = unitClassOne :=
  descended_component_unit

example : descendedContraction.hom 0 1 ≠ 0 := by
  intro h
  have hz := descended_component_unit
  rw [h] at hz
  have : unitClassOne = 0 := by simpa using hz.symm
  exact unitClassOne_ne_zero this

example :
    (Q.d 1 0).hom ((descendedContraction.hom 0 1).hom unitClassZero) = unitClassZero :=
  native_homotopy_comm_unit

example : IsZero (Q.homology 0) := homology_isZero 0
example : IsZero (Q.homology 1) := homology_isZero 1

end CokernelContractibleZModSix

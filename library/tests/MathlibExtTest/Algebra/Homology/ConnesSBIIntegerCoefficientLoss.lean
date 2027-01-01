/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.SBIPeriodicity
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero integral Connes boundary lost under coefficients

The b-differential is zero and the mixed operator is multiplication by two from
degree zero to degree one. The Connes construction supplies the actual exact SBI
sequence. Reduction modulo two kills its monic connecting map while retaining a
nonzero cyclic coefficient object, so the coefficient SBI diagram is not exact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ConnesSBIIntegerCoefficientLoss

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.NatSBIDiagram
open scoped TensorProduct ChangeOfRings ZeroObject

/-- The original category of integer modules. -/
abbrev C := ModuleCat.{0} ℤ

/-- The coefficient category in characteristic two. -/
abbrev D := ModuleCat.{0} (ZMod 2)

/-- The actual integer rank-one object. -/
def integerObject : C := ModuleCat.of ℤ ℤ

/-- The original scalar-two endomorphism. -/
def scalarTwo : integerObject ⟶ integerObject := (2 : ℕ) • 𝟙 integerObject

/-- Integer cancellation proves that the original scalar-two map is monic. -/
instance scalarTwo_mono : Mono scalarTwo := by
  apply (ModuleCat.mono_iff_injective scalarTwo).mpr
  intro x y h
  change Int.mul 2 (show ℤ from x) = Int.mul 2 (show ℤ from y) at h
  have hxy : (show ℤ from x) = (show ℤ from y) :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
  exact hxy

/-- The value on one detects the nonzero original scalar-two map. -/
lemma scalarTwo_ne_zero : scalarTwo ≠ 0 := by
  intro h
  have hh := congrArg (fun f : integerObject ⟶ integerObject => f.hom (1 : ℤ)) h
  change (2 : ℕ) • (1 : ℤ) = 0 at hh
  norm_num [two_nsmul] at hh

/-- Only degrees zero and one contain the original rank-one object. -/
def pairObject : ℕ → C
  | 0 => integerObject
  | 1 => integerObject
  | _ => 0

/-- The original chain complex has zero b-differential. -/
def pairComplex : ChainComplex C ℕ where
  X := pairObject
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The actual mixed operator is scalar two in degree zero and zero elsewhere. -/
def pairOperator : ∀ n, pairComplex.X n ⟶ pairComplex.X (n + 1)
  | 0 => scalarTwo
  | _ + 1 => 0

/-- The original maps give a mixed complex with its two endpoint equations. -/
def mixed : MixedComplex C where
  underlying := pairComplex
  B := pairOperator
  B_sq n := by
    change pairOperator n ≫ (0 : pairComplex.X (n + 1) ⟶ pairComplex.X (n + 1 + 1)) = 0
    exact comp_zero
  B_b_zero := by
    change pairOperator 0 ≫ (0 : pairComplex.X 1 ⟶ pairComplex.X 0) = 0
    exact comp_zero
  anticomm n := by
    change (pairOperator (n + 1) ≫ (0 : pairComplex.X (n + 2) ⟶ pairComplex.X (n + 1))) +
      ((0 : pairComplex.X (n + 1) ⟶ pairComplex.X n) ≫ pairOperator n) = 0
    simp only [comp_zero, zero_comp, add_zero] <;> rfl

/-- The actual mixed operator remains the chosen scalar-two map. -/
lemma mixed_B_zero : mixed.B 0 = scalarTwo := rfl

private def zeroHomologyData (n : ℕ) : (pairComplex.sc n).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros _ (by rfl) (by rfl)

/-- Native zero-differential homology data gives the original degree readout. -/
def homologyReadout (n : ℕ) : pairComplex.homology n ≅ pairComplex.X n :=
  (ShortComplex.LeftHomologyData.ofZeros (pairComplex.sc n) (by rfl) (by rfl)).homologyIso

/-- The chosen readout retains the original cycle inclusion after homology projection. -/
lemma homologyπ_readout (n : ℕ) :
    pairComplex.homologyπ n ≫ (homologyReadout n).hom = pairComplex.iCycles n := by
  let h := zeroHomologyData n
  have hi := h.cyclesIso_hom_comp_i
  change h.cyclesIso.hom ≫ 𝟙 (pairComplex.X n) = pairComplex.iCycles n at hi
  have hp := h.homologyπ_comp_homologyIso_hom
  change pairComplex.homologyπ n ≫ (homologyReadout n).hom =
    h.cyclesIso.hom ≫ 𝟙 (pairComplex.X n) at hp
  exact hp.trans hi

/-- The original induced homology operator has its scalar-two coordinate square. -/
lemma homologyB_readout_square :
    (homologyReadout 0).hom ≫ scalarTwo = mixed.homologyB 0 ≫ (homologyReadout 1).hom := by
  let e₀ : pairComplex.homology 0 ≅ integerObject := homologyReadout 0
  let e₁ : pairComplex.homology 1 ≅ integerObject := homologyReadout 1
  let i₀ : pairComplex.cycles 0 ⟶ integerObject := pairComplex.iCycles 0
  let i₁ : pairComplex.cycles 1 ⟶ integerObject := pairComplex.iCycles 1
  let cyclesArrow : pairComplex.cycles 0 ⟶ pairComplex.cycles 1 := mixed.cyclesB 0
  let homologyArrow : pairComplex.homology 0 ⟶ pairComplex.homology 1 := mixed.homologyB 0
  have hCycles : cyclesArrow ≫ i₁ = i₀ ≫ scalarTwo := mixed.cyclesB_iCycles 0
  have hHomology : pairComplex.homologyπ 0 ≫ homologyArrow =
      cyclesArrow ≫ pairComplex.homologyπ 1 := mixed.homologyπ_homologyB 0
  change e₀.hom ≫ scalarTwo = homologyArrow ≫ e₁.hom
  apply (cancel_epi (pairComplex.homologyπ 0)).mp
  have hLeft : pairComplex.homologyπ 0 ≫ (e₀.hom ≫ scalarTwo) = i₀ ≫ scalarTwo :=
    (Category.assoc (pairComplex.homologyπ 0) e₀.hom scalarTwo).symm.trans
      (congrArg (fun g : pairComplex.cycles 0 ⟶ integerObject => g ≫ scalarTwo)
        (homologyπ_readout 0))
  have hRight : (cyclesArrow ≫ pairComplex.homologyπ 1) ≫ e₁.hom = cyclesArrow ≫ i₁ :=
    (Category.assoc cyclesArrow (pairComplex.homologyπ 1) e₁.hom).trans
      (congrArg (fun g : pairComplex.cycles 1 ⟶ integerObject => cyclesArrow ≫ g)
        (homologyπ_readout 1))
  have hTarget : (cyclesArrow ≫ pairComplex.homologyπ 1) ≫ e₁.hom =
      pairComplex.homologyπ 0 ≫ (homologyArrow ≫ e₁.hom) :=
    (congrArg (fun g : pairComplex.cycles 0 ⟶ pairComplex.homology 1 => g ≫ e₁.hom)
      hHomology.symm).trans (Category.assoc (pairComplex.homologyπ 0) homologyArrow e₁.hom)
  exact hLeft.trans (hCycles.symm.trans (hRight.symm.trans hTarget))

/-- The actual homology operator is conjugate to the original scalar-two map. -/
lemma homologyB_scalar_character :
    mixed.homologyB 0 = (homologyReadout 0).hom ≫ scalarTwo ≫ (homologyReadout 1).inv := by
  let e₀ : pairComplex.homology 0 ≅ integerObject := homologyReadout 0
  let e₁ : pairComplex.homology 1 ≅ integerObject := homologyReadout 1
  change mixed.homologyB 0 = e₀.hom ≫ scalarTwo ≫ e₁.inv
  calc
    _ = (e₀.hom ≫ scalarTwo) ≫ e₁.inv := e₁.eq_comp_inv.mpr homologyB_readout_square.symm
    _ = _ := Category.assoc _ _ _

/-- The original mixed homology boundary is monic by its earned scalar coordinate formula. -/
instance mixed_homologyB_zero_mono : Mono (mixed.homologyB 0) := by
  let e₀ : pairComplex.homology 0 ≅ integerObject := homologyReadout 0
  let e₁ : pairComplex.homology 1 ≅ integerObject := homologyReadout 1
  have h : mixed.homologyB 0 = e₀.hom ≫ scalarTwo ≫ e₁.inv := homologyB_scalar_character
  have hMono : Mono (e₀.hom ≫ scalarTwo ≫ e₁.inv) := inferInstance
  exact h.symm ▸ hMono

/-- The original mixed homology boundary is nonzero. -/
lemma mixed_homologyB_zero_ne_zero : mixed.homologyB 0 ≠ 0 := by
  intro h
  apply scalarTwo_ne_zero
  let e₀ : pairComplex.homology 0 ≅ integerObject := homologyReadout 0
  let e₁ : pairComplex.homology 1 ≅ integerObject := homologyReadout 1
  let homologyArrow : pairComplex.homology 0 ⟶ pairComplex.homology 1 := mixed.homologyB 0
  have hB : homologyArrow = 0 := h
  have hReadout : e₀.hom ≫ scalarTwo = homologyArrow ≫ e₁.hom := homologyB_readout_square
  have hZero : homologyArrow ≫ e₁.hom = (0 : pairComplex.homology 0 ⟶ integerObject) :=
    (congrArg (fun g : pairComplex.homology 0 ⟶ pairComplex.homology 1 => g ≫ e₁.hom) hB).trans
      zero_comp
  apply (cancel_epi e₀.hom).mp
  exact hReadout.trans (hZero.trans (comp_zero (f := e₀.hom) (Z := integerObject)).symm)

/-- The Connes short exact sequence earns all three exact SBI pairs for this original complex. -/
lemma original_sbi_exact : mixed.connesSBIPresentation.sbiDiagram.Exact :=
  mixed.connesSBIPresentation.sbiDiagram_exact

/-- The actual Connes connecting map is nonzero, as detected by its original I-B product. -/
lemma original_connecting_ne_zero : mixed.connesCyclicData.B 0 ≠ 0 := by
  intro h
  apply mixed_homologyB_zero_ne_zero
  have hb := mixed.connes_I_comp_B_eq_homologyB 0
  rw [h, comp_zero] at hb
  exact hb.symm

/-- The actual Connes connecting map is monic, using the earned degree-zero inclusion. -/
instance original_connecting_mono : Mono (mixed.connesCyclicData.B 0) :=
  mixed.connes_mono_B_zero

/-- The original degree-zero periodicity arrow is zero because its connecting successor is monic. -/
lemma original_periodicity_zero : mixed.connesCyclicData.S 0 = 0 := by
  letI : Mono (mixed.connesSBIPresentation.sbiDiagram.B 0) := original_connecting_mono
  exact mixed.connesSBIPresentation.sbiDiagram.S_eq_zero_of_mono_B 0

/-- The actual integer-cast coefficient functor is extension of scalars. -/
def reduction : C ⥤ D := ModuleCat.extendScalars (Int.castRingHom (ZMod 2))

/-- The native extension/restriction adjunction gives additivity of this coefficient functor. -/
instance reduction_additive : reduction.Additive :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod 2))).left_adjoint_additive

/-- Characteristic two kills the doubled identity of every original integer module. -/
lemma reduction_doubleIdentity_zero (X : C) : reduction.map ((2 : ℕ) • 𝟙 X) = 0 := by
  rw [reduction.map_nsmul, reduction.map_id, two_nsmul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  calc
    x + x = ((1 : ZMod 2) + 1) • x := by simp only [add_smul, one_smul]
    _ = 0 := by
      have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [one_add_one_eq_two, htwo, zero_smul]

/-- Characteristic two kills the original scalar-two map after coefficient transport. -/
lemma reduction_scalarTwo_zero : reduction.map scalarTwo = 0 :=
  reduction_doubleIdentity_zero integerObject

/-- The original induced homology boundary disappears under the same coefficient functor. -/
lemma reduction_homologyB_zero : reduction.map (mixed.homologyB 0) = 0 := by
  let e₀ : pairComplex.homology 0 ≅ integerObject := homologyReadout 0
  let e₁ : pairComplex.homology 1 ≅ integerObject := homologyReadout 1
  have h : mixed.homologyB 0 = e₀.hom ≫ scalarTwo ≫ e₁.inv := homologyB_scalar_character
  calc
    _ = reduction.map (e₀.hom ≫ scalarTwo ≫ e₁.inv) :=
      congrArg (fun f : pairComplex.homology 0 ⟶ pairComplex.homology 1 => reduction.map f) h
    _ = reduction.map e₀.hom ≫ reduction.map (scalarTwo ≫ e₁.inv) :=
      reduction.map_comp _ _
    _ = reduction.map e₀.hom ≫ (reduction.map scalarTwo ≫ reduction.map e₁.inv) :=
      congrArg (fun f : reduction.obj integerObject ⟶ reduction.obj (pairComplex.homology 1) =>
        reduction.map e₀.hom ≫ f) (reduction.map_comp scalarTwo e₁.inv)
    _ = _ := by simp only [reduction_scalarTwo_zero, zero_comp, comp_zero] <;> rfl

/-- Apply the same coefficient functor to the actual original mixed complex. -/
def mappedMixed : MixedComplex D := reduction.mapMixedComplexObj mixed

/-- The actual mapped mixed operator is zero in degree zero. -/
lemma mappedMixed_B_zero : mappedMixed.B 0 = 0 := reduction_scalarTwo_zero

/-- The mapped mixed complex has its own earned exact Connes SBI sequence. -/
lemma mappedMixed_sbi_exact : mappedMixed.connesSBIPresentation.sbiDiagram.Exact :=
  mappedMixed.connesSBIPresentation.sbiDiagram_exact

/-- The actual characteristic-two unit tensor in the coefficient image of the integer object. -/
def coefficientUnit : reduction.obj integerObject :=
  (1 : ZMod 2) ⊗ₜ[ℤ, Int.castRingHom (ZMod 2)] (1 : ℤ)

private abbrev leftModule : C :=
  (ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The tensor-unit readout detects a nonzero coefficient object. -/
lemma coefficientUnit_ne_zero : coefficientUnit ≠ 0 := by
  intro h
  let unit : leftModule := (1 : ZMod 2)
  let readout := TensorProduct.rid ℤ leftModule
  have hUnit : readout coefficientUnit = unit := by
    change TensorProduct.rid ℤ leftModule (unit ⊗ₜ[ℤ] (1 : ℤ)) = unit
    exact (TensorProduct.rid_tmul unit (1 : ℤ)).trans (one_smul ℤ unit)
  have hZero : readout 0 = 0 := map_zero readout
  have hh := congrArg (fun x : (reduction.obj integerObject).carrier => readout x) h
  have h1 : (1 : ZMod 2) = 0 := hUnit.symm.trans (hh.trans hZero)
  exact one_ne_zero h1

/-- The coefficient image of the original rank-one object has nonzero identity. -/
lemma coefficient_identity_ne_zero : (𝟙 (reduction.obj integerObject) :
    reduction.obj integerObject ⟶ reduction.obj integerObject) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : reduction.obj integerObject ⟶ reduction.obj integerObject =>
    f.hom coefficientUnit) h
  change coefficientUnit = 0 at hh
  exact coefficientUnit_ne_zero hh

/-- The earned degree-zero cyclic comparison identifies the original cyclic object with integers. -/
def cyclicZeroReadout : mixed.connesCyclicData.HC 0 ≅ integerObject := by
  letI := mixed.connesCyclicData.isIso_I_zero
  exact (asIso (mixed.connesCyclicData.I 0)).symm ≪≫ homologyReadout 0

/-- The actual cyclic coefficient object remains nonzero. -/
lemma cyclic_coefficient_identity_ne_zero : (𝟙 (reduction.obj (mixed.connesCyclicData.HC 0)) :
    reduction.obj (mixed.connesCyclicData.HC 0) ⟶
      reduction.obj (mixed.connesCyclicData.HC 0)) ≠ 0 := by
  intro h
  let e := reduction.mapIso cyclicZeroReadout
  have hh := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
  have hz : (𝟙 (reduction.obj integerObject) :
      reduction.obj integerObject ⟶ reduction.obj integerObject) = 0 := by
    simpa only [Category.id_comp, Iso.inv_hom_id, comp_zero, zero_comp] using hh
  exact coefficient_identity_ne_zero hz

/-- The actual coefficient SBI diagram loses exactness while its middle object stays nonzero. -/
lemma coefficient_sbi_not_exact : ¬ (mixed.connesCoefficientSBI reduction).Exact :=
  mixed.connesCoefficientSBI_not_exact reduction reduction_homologyB_zero
    cyclic_coefficient_identity_ne_zero

/-- The earned SBI sequence witnesses that this coefficient functor does not preserve homology. -/
lemma reduction_not_preservesHomology : ¬ reduction.PreservesHomology := by
  intro h
  letI := h
  exact coefficient_sbi_not_exact (mixed.connesCoefficientSBI_exact reduction)

/-- The same scalar-two control detects loss of faithfulness. -/
lemma reduction_not_faithful : ¬ reduction.Faithful := by
  intro h
  letI := h
  apply scalarTwo_ne_zero
  apply reduction.map_injective
  simpa only [reduction.map_zero] using reduction_scalarTwo_zero

/-- The real integral boundary and the nonzero coefficient exactness obstruction coexist. -/
example : mixed.connesCyclicData.B 0 ≠ 0 ∧
    ¬ (mixed.connesCoefficientSBI reduction).Exact ∧ ¬ reduction.PreservesHomology :=
  ⟨original_connecting_ne_zero, coefficient_sbi_not_exact, reduction_not_preservesHomology⟩

/-- The two coefficient constructions retain their distinct earned exactness outcomes. -/
example : mappedMixed.connesSBIPresentation.sbiDiagram.Exact ∧
    ¬ (mixed.connesCoefficientSBI reduction).Exact ∧ mappedMixed.B 0 = 0 :=
  ⟨mappedMixed_sbi_exact, coefficient_sbi_not_exact, mappedMixed_B_zero⟩

end ConnesSBIIntegerCoefficientLoss

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomologyFaces
public import MathlibExtTest.Algebra.Homology.CofiberIntegerTensorLocalLoss
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The actual integer two-four-eight cofiber class

Three original doubling maps compose to multiplication by eight.
The direct first face sends the target unit to the class of four,
and both iterated first maps have the same value. Reduction modulo
eight descends through the triple cofiber and detects four as nonzero.
Thus the cofiber face identities retain a genuine nonzero integral
class with its computed ordered-factor value.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.CofiberOctahedralIntegerEightReadout

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberComposition HomologicalComplex.CofiberOctahedral
open CofiberIntegerTensorLocalLoss

/-- The modulo-eight target is the actual nonzero integer module. -/
abbrev U : C := ModuleCat.of ℤ (ZMod 8)

/-- Its detector complex is the native degree-zero single complex. -/
abbrev Q : ChainComplex C ℤ := (single C (.down ℤ) 0).obj U

/-- The original integer reduction is a native integer-linear map. -/
def reduction : Z ⟶ U :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 8)).toIntLinearMap

/-- Reduction induces its native chain map. -/
def reductionMap : K ⟶ Q := (single C (.down ℤ) 0).map reduction

/-- Original doubling is scalar two on the free integer module. -/
theorem two_eq_scalar : two = (2 : ℤ) • 𝟙 Z := by
  simp [two, two_smul]

/-- The ordered threefold original composition is scalar eight. -/
theorem three_two_eq_eight : (two ≫ two) ≫ two = (8 : ℤ) • 𝟙 Z := by
  rw [two_eq_scalar]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, smul_smul]
  norm_num

/-- The actual modulo-eight reduction kills the triple original scalar. -/
theorem eight_reduction_zero : ((two ≫ two) ≫ two) ≫ reduction = 0 := by
  rw [three_two_eq_eight]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction ((8 : ℤ) • x) = 0
  simp [reduction, zsmul_eq_mul]

/-- The actual triple chain map is killed by its reduction detector. -/
theorem triple_reduction_zero : ((arrow ≫ arrow) ≫ arrow) ≫ reductionMap = 0 := by
  simp only [arrow, reductionMap, ← Functor.map_comp, eight_reduction_zero, Functor.map_zero]

/-- The original modulo-eight detector descends through the left triple cofiber. -/
def detector : homotopyCofiber ((arrow ≫ arrow) ≫ arrow) ⟶ Q :=
  homotopyCofiber.desc _ reductionMap (Homotopy.ofEq triple_reduction_zero)

/-- The target detector has its native single homology chart. -/
def residueHomologyIso : Q.homology 0 ≅ U := singleObjHomologySelfIso (.down ℤ) 0 U

/-- The original unit is its native rank-one homology class. -/
def unitClass : K.homology 0 := sourceHomologyIso.inv (1 : ℤ)

/-- The direct original first face produces a class in the right triple cofiber. -/
def directClass : (homotopyCofiber (arrow ≫ (arrow ≫ arrow))).homology 0 :=
  homologyMap (homotopyCofiber.inr arrow ≫ first arrow (arrow ≫ arrow)) 0 unitClass

/-- The two iterated first maps produce their actual right-triple class. -/
def iteratedClass : (homotopyCofiber (arrow ≫ (arrow ≫ arrow))).homology 0 :=
  homologyMap (homotopyCofiber.inr arrow ≫ first arrow arrow ≫
    first (arrow ≫ arrow) arrow ≫ (associatorIso arrow arrow arrow).hom) 0 unitClass

/-- The two actual face constructions agree on the original unit class. -/
theorem iteratedClass_directClass : iteratedClass = directClass := by
  unfold iteratedClass directClass
  congr 2
  rw [first_face]

/-- The detector on the right triple cofiber uses the actual inverse associator. -/
def rightDetector : homotopyCofiber (arrow ≫ (arrow ≫ arrow)) ⟶ Q :=
  (associatorIso arrow arrow arrow).inv ≫ detector

/-- The right-triple target inclusion retains the original reduction. -/
theorem inr_rightDetector :
    homotopyCofiber.inr (arrow ≫ (arrow ≫ arrow)) ≫ rightDetector = reductionMap := by
  unfold rightDetector detector
  rw [← Category.assoc, inr_associatorIso_inv, homotopyCofiber.inr_desc]

/-- The direct target unit is read as the actual class of four modulo eight. -/
theorem directClass_readout :
    residueHomologyIso.hom (homologyMap rightDetector 0 directClass) = (4 : ZMod 8) := by
  unfold directClass
  rw [← ModuleCat.comp_apply]
  change (homologyMap (homotopyCofiber.inr arrow ≫ first arrow (arrow ≫ arrow)) 0 ≫
    homologyMap rightDetector 0 ≫ residueHomologyIso.hom) unitClass = (4 : ZMod 8)
  rw [← Category.assoc, ← homologyMap_comp, inr_first,
    Category.assoc, inr_rightDetector]
  simp only [arrow, reductionMap, ← Functor.map_comp,
    singleObjHomologySelfIso_hom_naturality, unitClass, sourceHomologyIso]
  norm_num [two, reduction]

/-- The detected triple cofiber class is nonzero. -/
theorem directClass_nonzero : directClass ≠ 0 := by
  intro h
  have hr := directClass_readout
  rw [h, map_zero, map_zero] at hr
  exact (by decide : (0 : ZMod 8) ≠ 4) hr

/-- The iterated original first maps retain that same nonzero modulo-eight value. -/
theorem iterated_nonzero_readout : iteratedClass ≠ 0 ∧
    residueHomologyIso.hom (homologyMap rightDetector 0 iteratedClass) = (4 : ZMod 8) := by
  rw [iteratedClass_directClass]
  exact ⟨directClass_nonzero, directClass_readout⟩

end MathlibExtTest.CofiberOctahedralIntegerEightReadout

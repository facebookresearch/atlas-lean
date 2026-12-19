/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyCriteria
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Connected original parallel arrows and nonzero ZMod eight classes

The native walking parallel pair has two noninvertible arrows. Its
actual module diagram sends them to multiplication by two and three.
The original homology class of multiplication by four is nonzero and
is killed along the first arrow, while the second original homology
map is invertible. A genuinely unbounded zero-differential diagram
complex retains both arrows through the native assembly equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ConnectedParallelFunctorComplexZModEight

open CategoryTheory CategoryTheory.Limits HomologicalComplex

/-- The original coefficient module is ZMod eight over the integers. -/
abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 8)

/-- The first original parallel map is multiplication by two. -/
def twoMap : V ⟶ V := (2 : ℤ) • 𝟙 V

/-- The second original parallel map is multiplication by three. -/
def threeMap : V ⟶ V := (3 : ℤ) • 𝟙 V

/-- The original nonzero class representative is multiplication by four. -/
def fourMap : V ⟶ V := (4 : ℤ) • 𝟙 V

/-- Multiplication by four is nonzero on the actual original coefficient module. -/
theorem fourMap_ne_zero : fourMap ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f.hom (1 : ZMod 8)) h
  change (4 : ℤ) • (1 : ZMod 8) = 0 at hx
  norm_num at hx

/-- The original four point is killed by the actual multiplication-by-two arrow. -/
theorem fourMap_comp_twoMap : fourMap ≫ twoMap = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • ((4 : ℤ) • x) = 0
  rw [smul_smul]
  rw [← Int.cast_smul_eq_zsmul (R := ZMod 8)]
  norm_num

/-- Multiplication by three is its own inverse on the original ZMod eight module. -/
theorem threeMap_comp_threeMap : threeMap ≫ threeMap = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) • ((3 : ℤ) • x) = x
  rw [smul_smul]
  rw [← Int.cast_smul_eq_zsmul (R := ZMod 8)]
  norm_num

/-- The actual original multiplication-by-three map gives a concrete module isomorphism. -/
def threeIso : V ≅ V where
  hom := threeMap
  inv := threeMap
  hom_inv_id := threeMap_comp_threeMap
  inv_hom_id := threeMap_comp_threeMap

/-- The connected native diagram retains both distinct original coefficient arrows. -/
def diagram : WalkingParallelPair ⥤ ModuleCat ℤ := parallelPair twoMap threeMap

/-- The original zero-differential row is a row of connected coefficient diagrams. -/
def row : ShortComplex (WalkingParallelPair ⥤ ModuleCat ℤ) :=
  ShortComplex.mk (0 : diagram ⟶ diagram) (0 : diagram ⟶ diagram) (by simp)

/-- The first native evaluated row retains the actual original module. -/
def rowZero : ShortComplex (ModuleCat ℤ) :=
  row.map ((evaluation WalkingParallelPair (ModuleCat ℤ)).obj .zero)

/-- The second native evaluated row retains the same actual original module. -/
def rowOne : ShortComplex (ModuleCat ℤ) :=
  row.map ((evaluation WalkingParallelPair (ModuleCat ℤ)).obj .one)

/-- The native first-arrow row map is induced by the original noninvertible index arrow. -/
def leftRowMap : rowZero ⟶ rowOne :=
  row.mapNatTrans ((evaluation WalkingParallelPair (ModuleCat ℤ)).map
    WalkingParallelPairHom.left)

/-- The native second-arrow row map retains the original multiplication-by-three arrow. -/
def rightRowMap : rowZero ⟶ rowOne :=
  row.mapNatTrans ((evaluation WalkingParallelPair (ModuleCat ℤ)).map
    WalkingParallelPairHom.right)

/-- The original four map gives an actual class in native first-row homology. -/
def originalFourClass : V ⟶ rowZero.homology :=
  rowZero.liftCycles fourMap (by rw [show rowZero.g = 0 from rfl, Category.comp_zero]) ≫
    rowZero.homologyπ

/-- The original native homology class is nonzero, with no supplied comparison isomorphism. -/
theorem originalFourClass_ne_zero : originalFourClass ≠ 0 := by
  intro h
  letI := rowZero.isIso_homologyπ (show rowZero.f = 0 from rfl)
  have hk : rowZero.liftCycles fourMap
      (by rw [show rowZero.g = 0 from rfl, Category.comp_zero]) = 0 := by
    apply (cancel_mono rowZero.homologyπ).mp
    simpa only [originalFourClass, Category.zero_comp] using h
  have hfour : fourMap = 0 := by
    rw [← rowZero.liftCycles_i fourMap
      (by rw [show rowZero.g = 0 from rfl, Category.comp_zero]), hk, Category.zero_comp]
  exact fourMap_ne_zero hfour

/-- The actual first-arrow cycle map kills the original four cycle. -/
theorem originalFourCycle_left_zero :
    rowZero.liftCycles fourMap
        (by rw [show rowZero.g = 0 from rfl, Category.comp_zero]) ≫
      ShortComplex.cyclesMap leftRowMap = 0 := by
  apply (cancel_mono rowOne.iCycles).mp
  rw [Category.assoc, ShortComplex.cyclesMap_i, ← Category.assoc,
    ShortComplex.liftCycles_i, Category.zero_comp]
  change fourMap ≫ twoMap = 0
  exact fourMap_comp_twoMap

/-- The nonzero original homology class is killed by the actual first-arrow homology map. -/
theorem originalFourClass_left_zero :
    originalFourClass ≫ ShortComplex.homologyMap leftRowMap = 0 := by
  dsimp only [originalFourClass]
  rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc,
    originalFourCycle_left_zero, Category.zero_comp]

/-- The actual first-arrow homology map is nonmonic on the original coefficient class. -/
theorem left_homologyMap_not_mono : ¬ Mono (ShortComplex.homologyMap leftRowMap) := by
  intro h
  letI := h
  have hz : originalFourClass = 0 := by
    apply (cancel_mono (ShortComplex.homologyMap leftRowMap)).mp
    rw [originalFourClass_left_zero, Category.zero_comp]
  exact originalFourClass_ne_zero hz

/-- Actual module component inverses earn invertibility of the original second-arrow row map. -/
theorem rightRowMap_isIso : IsIso rightRowMap := by
  letI : IsIso threeMap := threeIso.isIso_hom
  letI : IsIso rightRowMap.τ₁ := by change IsIso threeMap; infer_instance
  letI : IsIso rightRowMap.τ₂ := by change IsIso threeMap; infer_instance
  letI : IsIso rightRowMap.τ₃ := by change IsIso threeMap; infer_instance
  exact ShortComplex.isIso_of_isIso rightRowMap

/-- The actual native second-arrow homology map is invertible. -/
theorem right_homologyMap_isIso : IsIso (ShortComplex.homologyMap rightRowMap) := by
  letI := rightRowMap_isIso
  infer_instance

/-- The original nonzero four class stays nonzero along the actual second homology arrow. -/
theorem originalFourClass_right_ne_zero :
    originalFourClass ≫ ShortComplex.homologyMap rightRowMap ≠ 0 := by
  intro h
  letI := right_homologyMap_isIso
  have hz : originalFourClass = 0 := by
    apply (cancel_mono (ShortComplex.homologyMap rightRowMap)).mp
    simpa only [Category.zero_comp] using h
  exact originalFourClass_ne_zero hz

/-- The native second index arrow itself is not an isomorphism. -/
theorem right_index_arrow_not_isIso :
    ¬ IsIso (WalkingParallelPairHom.right : WalkingParallelPair.zero ⟶ .one) := by
  intro h
  letI := h
  have u : WalkingParallelPair.one ⟶ WalkingParallelPair.zero :=
    inv WalkingParallelPairHom.right
  cases u

/-- A genuinely unbounded original diagram complex retains the connected parallel-arrow diagram. -/
def unboundedDiagramComplex : CochainComplex
    (WalkingParallelPair ⥤ ModuleCat ℤ) ℤ where
  X _ := diagram
  d _ _ := 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

/-- Native assembly of the original complex-valued functor retains every first-arrow component. -/
theorem assembled_first_arrow (i : ℤ) :
    ((HomologicalComplex.ofFunctor unboundedDiagramComplex.asFunctor).X i).map
      WalkingParallelPairHom.left = twoMap := rfl

/-- Native assembly also retains every original second-arrow component. -/
theorem assembled_second_arrow (i : ℤ) :
    ((HomologicalComplex.ofFunctor unboundedDiagramComplex.asFunctor).X i).map
      WalkingParallelPairHom.right = threeMap := rfl

/-- The actual assembly equivalence uses the original identity components in every degree. -/
theorem assembled_original_unit (i : ℤ) (j : WalkingParallelPair) :
    ((HomologicalComplex.functorComplexUnitIso unboundedDiagramComplex).hom.f i).app j =
      𝟙 (diagram.obj j) := rfl

end ConnectedParallelFunctorComplexZModEight

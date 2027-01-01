/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.RightSlant.Readouts
import MathlibExt.AlgebraicTopology.SingularHomology.Slant.Grading
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import Mathlib.Tactic

open CategoryTheory HomologicalComplex ChainComplex.RightSlant AlgebraicTopology.SingularSlant
open scoped TensorProduct MonoidalCategory
noncomputable section
namespace SlantTests

private abbrev E : ChainComplex (ModuleCat ℤ) ℕ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0
  shape _ _ _ := rfl

private lemma dE (i j : ℕ) : E.d i j = 0 := rfl
private lemma dTensor (i j : ℕ) : (tensorObj E E).d i j = 0 := by
  by_cases h : j + 1 = i
  · subst i
    apply mapBifunctor.hom_ext (K₁ := E) (K₂ := E) (F := MonoidalCategory.curriedTensor _)
      (c := .down ℕ); intro p q he
    rw [ιTensorObj_comp_d_down_nat E E p q j he]
    split_ifs <;> simp [MonoidalCategory.tensorHom_def]
  · exact (tensorObj E E).shape _ _ h

private lemma zeroDual {T : ChainComplex (ModuleCat ℤ) ℕ} (h : ∀ i j, T.d i j = 0) (i j : ℕ) :
    (cochains T).d i j = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
  change T.X i ⟶ ModuleCat.of ℤ ℤ at b
  change T.d j i ≫ b = 0
  rw [h, Limits.zero_comp]

private def cycle {c : ComplexShape ℕ} (T : HomologicalComplex (ModuleCat ℤ) c)
    (h : ∀ i j, T.d i j = 0) (i : ℕ) : T.X i ⟶ T.cycles i :=
  T.liftCycles (𝟙 _) _ rfl (by rw [h, Limits.comp_zero])
private lemma read_cycle {c : ComplexShape ℕ} (T : HomologicalComplex (ModuleCat ℤ) c)
    (h : ∀ i j, T.d i j = 0) (i : ℕ) (x : T.X i) : T.iCycles i (cycle T h i x) = x :=
  ConcreteCategory.congr_hom (T.liftCycles_i (𝟙 _) _ rfl _) x

private lemma read_class {c : ComplexShape ℕ} (T : HomologicalComplex (ModuleCat ℤ) c)
    (h : ∀ i j, T.d i j = 0) (i : ℕ) (z : T.cycles i) :
    (zeroDifferentialHomologyIso T i h).hom (T.homologyπ i z) = T.iCycles i z := by
  have ez : cycle T h i (T.iCycles i z) = z := (ModuleCat.mono_iff_injective (T.iCycles i)).mp
    inferInstance (read_cycle T h i (T.iCycles i z))
  have e := ConcreteCategory.congr_hom (zeroDifferentialClassMap_homologyIso T i h) (T.iCycles i z)
  change (zeroDifferentialHomologyIso T i h).hom
    (T.homologyπ i (cycle T h i (T.iCycles i z))) = _ at e
  rwa [ez] at e

private def a : E.X 1 ⟶ ModuleCat.of ℤ ℤ := 5 • 𝟙 _
private def f : (tensorObj E E).X 2 ⟶ ModuleCat.of ℤ ℤ := contract E E 1 1 2 rfl (2 • 𝟙 _)

-- Both degrees are odd. The published homology product has positive coefficient 30, not -30.
example : (zeroDifferentialHomologyIso E 1 dE).hom (homological E E 1 1
    (((cochains E).homologyπ 1 (cycle _ (zeroDual dE) 1 a)) ⊗ₜ[ℤ]
      ((tensorObj E E).homologyπ 2 (cycle _ dTensor 2 (cell E E 1 1 2 rfl (2 : ℤ) (3 : ℤ)))))) =
    (30 : ℤ) := by
  rw [homological_read, read_class, cycleValue_read, read_cycle]
  apply (congrArg (fun b : (cochains E).X 1 => contract E E 1 1 2 rfl b
    (cell E E 1 1 2 rfl (2 : ℤ) (3 : ℤ))) (read_cycle (cochains E) (zeroDual dE) 1 a)).trans
  exact (contract_cell E E 1 1 (2 : ℤ) (3 : ℤ) a).trans (by decide)

-- The other slant eats a product cohomology class and a right homology class.
example : ModuleCat.Hom.hom (A := E.X 1) (B := ModuleCat.of ℤ ℤ)
    ((zeroDifferentialHomologyIso (cochains E) 1 (zeroDual dE)).hom (cohomological E E 1 1
      (((cochains (tensorObj E E)).homologyπ 2 (cycle _ (zeroDual dTensor) 2 f)) ⊗ₜ[ℤ]
        (E.homologyπ 1 (cycle E dE 1 (3 : ℤ)))))) (7 : ℤ) = (42 : ℤ) := by
  rw [cohomological_read, read_class, cocycle_on_cell, read_cycle]
  apply (congrArg (fun b : (cochains (tensorObj E E)).X 2 => ModuleCat.Hom.hom
    (A := (tensorObj E E).X 2) (B := ModuleCat.of ℤ ℤ) b (cell E E 1 1 2 rfl (7 : ℤ) (3 : ℤ)))
    (read_cycle (cochains (tensorObj E E)) (zeroDual dTensor) 2 f)).trans
  exact (contract_cell E E 1 1 (7 : ℤ) (3 : ℤ) (2 • 𝟙 _)).trans (by decide)

example : contract E E 1 1 2 rfl a (cell E E 0 2 2 rfl (2 : ℤ) (3 : ℤ)) = 0 :=
  ConcreteCategory.congr_hom (contract_other E E 1 1 0 2 rfl (by decide) a) ((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ))

-- Here both factors have a nonzero differential (the identity from degree one to zero).
private abbrev disk : ChainComplex (ModuleCat ℤ) ℕ := ChainComplex.of
  (fun _ => ModuleCat.of ℤ ℤ) (fun n => if n = 0 then 𝟙 _ else 0) (fun n => by simp)
private def five : disk.X 0 ⟶ ModuleCat.of ℤ ℤ := 5 • 𝟙 _
example : contract disk disk 1 0 1 rfl five ((tensorObj disk disk).d 2 1
    (cell disk disk 1 1 2 rfl (2 : ℤ) (3 : ℤ))) = (-30 : ℤ) := by
  rw [cell_d_both disk disk 0 0 1 rfl, map_add, map_zsmul]
  have h := ConcreteCategory.congr_hom (contract_other disk disk 1 0 0 1 rfl (by decide) five)
    ((disk.d 1 0 (2 : ℤ)) ⊗ₜ[ℤ] (3 : ℤ))
  change contract disk disk 1 0 1 rfl five (cell disk disk 0 1 1 rfl _ _) = 0 at h
  rw [h, zero_add, contract_cell]; decide

example (b : (cochains (tensorObj E disk)).cycles 2) :
    (cochains E).homologyπ 1 (cocycleSlice E disk 1 1
      (b ⊗ₜ[ℤ] disk.toCycles 2 1 (2 : ℤ))) = 0 := boundary_right E disk 1 1 b _
example (b : (cochains (tensorObj E disk)).cycles 0) :
    (cochains E).homologyπ 0 (cocycleSlice E disk 0 0
      (b ⊗ₜ[ℤ] disk.toCycles 1 0 (3 : ℤ))) = 0 := boundary_right E disk 0 0 b _
example (b : (cochains (tensorObj disk E)).X 1) (y : E.cycles 1) :
    (cochains disk).homologyπ 1 (cocycleSlice disk E 1 1
      (((cochains _).toCycles 1 2 b) ⊗ₜ[ℤ] y)) = 0 := coboundary_left disk E 1 1 1 b y

example (R : Type) [CommRing R] (X Y : TopCat) :
    (chains R (TopCat.of (X × Y))).homology 3 ⊗ (cochains (chains R Y)).homology 2 ⟶
    (chains R X).homology 1 := homologySlant R X Y 2 1
example (R : Type) [CommRing R] (X Y : TopCat) :
    (cochains (chains R (TopCat.of (X × Y)))).homology 3 ⊗ (chains R Y).homology 2 ⟶
    (cochains (chains R X)).homology 1 := cohomologySlant R X Y 1 2
example (X Y : TopCat) : (chains ℤ (TopCat.of (X × Y))).homology 0 ⊗
    (cochains (chains ℤ Y)).homology 0 ⟶ (chains ℤ X).homology 0 := homologySlant ℤ X Y 0 0

-- Changing the right input by this coboundary cannot affect a homological slant, although
-- its underlying degree-one cochain is not zero (the first disk differential is the identity).
example (z : (tensorObj E disk).homology 2) : homological E disk 1 1
    (((cochains disk).homologyπ 1 ((cochains disk).toCycles 0 1 five)) ⊗ₜ[ℤ] z) = 0 := by
  have hz : (cochains disk).homologyπ 1 ((cochains disk).toCycles 0 1 five) = 0 :=
    ConcreteCategory.congr_hom ((cochains disk).toCycles_comp_homologyπ 0 1) five
  rw [hz, TensorProduct.zero_tmul, map_zero]
example : ((cochains disk).iCycles 1 ((cochains disk).toCycles 0 1 five) :
    disk.X 1 ⟶ ModuleCat.of ℤ ℤ) ≠ 0 := by
  have e := ConcreteCategory.congr_hom ((cochains disk).toCycles_i 0 1) five
  intro h
  have q : disk.d 1 0 ≫ five = 0 := e.symm.trans h
  have hv := ConcreteCategory.congr_hom q (1 : ℤ)
  change (5 : ℤ) * 1 = 0 at hv; omega

example (X Y : TopCat) (b : (cochains (chains ℤ (TopCat.of (X × Y)))).cycles 3)
    (y : (chains ℤ Y).cycles 1) (x : (chains ℤ X).X 2) :
    ModuleCat.Hom.hom (A := (chains ℤ X).X 2) (B := ModuleCat.of ℤ ℤ) ((cochains _).iCycles 2
      (cocycleSlice _ _ 2 1 ((cyclesMap (pullShuffle ℤ X Y) 3 b) ⊗ₜ[ℤ] y))) x =
    ModuleCat.Hom.hom (A := (chains ℤ (TopCat.of (X × Y))).X 3) (B := ModuleCat.of ℤ ℤ)
      ((cochains _).iCycles 3 b) ((fromTensor ℤ X Y).f 3
        (cell _ _ 2 1 3 rfl x ((chains ℤ Y).iCycles 1 y))) := shuffle_read ℤ X Y 2 1 b y x

example (X Y : TopCat) : homologyAt ℤ X Y 1 2 (-1) (by decide) = 0 ∧
    cohomologyAt ℤ X Y 1 2 (-1) (by decide) = 0 := of_lt ℤ X Y 1 2 (by decide)

end SlantTests

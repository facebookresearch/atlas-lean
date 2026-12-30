/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.IdealWordSpans
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basis
meta import Mathlib.Tactic.FinCases

/-!
# Ideal word spans of a two-sided matrix ideal

The first factor of a product of two rational matrix algebras is a two-sided nonunital
subalgebra. Adjacent multiplication takes the word `(E₀₁, E₁₀)` from ideal-entry count two to
one and gives the nonzero matrix `E₀₀`. Its pure tensor belongs to the word span at threshold
one. Antitonicity gives membership in the same span with threshold zero.
-/

noncomputable section

open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace MathlibExtTest.HochschildIdealWordSpans

private abbrev Q := Matrix (Fin 2) (Fin 2) ℚ
private abbrev A := Q × Q

private def I : NonUnitalSubalgebra ℚ A where
  carrier := {a | a.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.2 + b.2 = 0
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    rw [ha, hb, add_zero]
  mul_mem' {a b} _ha hb := by
    change a.2 * b.2 = 0
    change b.2 = 0 at hb
    rw [hb, mul_zero]
  smul_mem' r a ha := by
    change r • a.2 = 0
    change a.2 = 0 at ha
    rw [ha, smul_zero]

private instance : I.IsTwoSided where
  mul_mem_left a {x} hx := by
    change a.2 * x.2 = 0
    change x.2 = 0 at hx
    rw [hx, mul_zero]
  mul_mem_right {x} hx a := by
    change x.2 * a.2 = 0
    change x.2 = 0 at hx
    rw [hx, zero_mul]

private abbrev x : A := (Matrix.single 0 1 (1 : ℚ), 0)
private abbrev y : A := (Matrix.single 1 0 (1 : ℚ), 0)
private abbrev word : Fin 2 → A := Fin.cons x (fun _ : Fin 1 => y)
private abbrev face : Fin 1 → A := hochschildMulAdjacent (0 : Fin 1) word

private abbrev oneFactor : TensorPower ℚ 1 A ≃ₗ[ℚ] A :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0

private theorem word_count : idealEntryCount ℚ A I word = 2 := by
  classical
  have hm (i : Fin 2) : word i ∈ I.toSubmodule := by
    fin_cases i <;> rfl
  simp [idealEntryCount, hm]

/-- In this word, the adjacent multiplication attains the lower bound on the ideal-entry count. -/
private theorem face_count : idealEntryCount ℚ A I face = 1 := by
  classical
  have h := idealEntryCount_mulAdjacent ℚ A I (0 : Fin 1) word
  change idealEntryCount ℚ A I word - 1 ≤ idealEntryCount ℚ A I face at h
  rw [word_count] at h
  refine le_antisymm ?_ h
  unfold idealEntryCount
  exact card_finset_fin_le _

private theorem face_readout : (oneFactor (PiTensorProduct.tprod ℚ face)).1 0 0 = 1 := by
  have h : oneFactor (PiTensorProduct.tprod ℚ face) = face 0 :=
    PiTensorProduct.subsingletonEquiv_apply_tprod 0 face
  have hmul : face 0 = x * y := rfl
  rw [h, hmul]
  change ((Matrix.single 0 1 (1 : ℚ) : Q) * (Matrix.single 1 0 (1 : ℚ) : Q)) 0 0 = 1
  simp only [Matrix.single_mul_single_same, Matrix.single_apply_same, one_mul]

private theorem face_ne_zero : PiTensorProduct.tprod ℚ face ≠ 0 := by
  intro h
  have hz : oneFactor (PiTensorProduct.tprod ℚ face) = 0 :=
    (congrArg oneFactor h).trans oneFactor.map_zero
  have value := congrArg (fun z : A => z.1 0 0) hz
  change (oneFactor (PiTensorProduct.tprod ℚ face)).1 0 0 = (0 : ℚ) at value
  exact one_ne_zero (face_readout.symm.trans value)

/-- Adjacent multiplication attains the counting bound on the matrix word. -/
example : idealEntryCount ℚ A I word = 2 ∧ idealEntryCount ℚ A I face = 1 :=
  ⟨word_count, face_count⟩

/-- The adjacent product gives a nonzero tensor that remains in the span at the lower threshold. -/
example : PiTensorProduct.tprod ℚ face ≠ 0 ∧
    PiTensorProduct.tprod ℚ face ∈ idealWordSpan ℚ A I 1 1 ∧
    PiTensorProduct.tprod ℚ face ∈ idealWordSpan ℚ A I 1 0 := by
  have hmem : PiTensorProduct.tprod ℚ face ∈ idealWordSpan ℚ A I 1 1 := by
    apply Submodule.subset_span
    exact ⟨face, face_count.ge, rfl⟩
  have hmono := idealWordSpan_antitone ℚ A I 1 (r := 1) (s := 0) (Nat.zero_le 1)
  exact ⟨face_ne_zero, hmem, hmono hmem⟩

end MathlibExtTest.HochschildIdealWordSpans

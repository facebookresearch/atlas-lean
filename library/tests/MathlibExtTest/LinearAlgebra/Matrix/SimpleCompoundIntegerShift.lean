/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.Matrix.SimpleCompoundIntegerShift

/-! # Scalar shifts of a diagonal matrix with eigenvalues 1, 2, 3 and 6 -/

open scoped BigOperators

namespace CompoundShiftExamples

private def labelsZ : Fin 4 → ℤ := ![1, 2, 3, 6]
private noncomputable def v (i : Fin 4) : ℂ := (labelsZ i : ℂ)
private noncomputable abbrev A := Matrix.diagonal v
private abbrev Pair := Set.powersetCard (Fin 4) 2

private theorem original_simple : A.charpoly.roots.Nodup := by
  have h : ∀ i j : Fin 4, labelsZ i = labelsZ j → i = j := by decide
  let e : Fin 4 ↪ ℂ := ⟨v, fun i j hij ↦ h i j (Int.cast_injective (α := ℂ) hij)⟩
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (v i))) =
      ∏ z ∈ Finset.univ.map e, (Polynomial.X - Polynomial.C z) :=
    (Finset.prod_map Finset.univ e (fun z ↦ Polynomial.X - Polynomial.C z)).symm
  rw [Matrix.charpoly_diagonal, hprod, Polynomial.roots_prod_X_sub_C]
  exact (Finset.univ.map e).nodup

example : (2 - 1) * ((4 : ℕ).choose 2).choose 2 = 15 := by decide

-- The public theorem gives some bounded shift, not necessarily the explicit witness 4 below.
example : ∃ t : ℕ, t ≤ 15 ∧ IsUnit (A - (t : ℂ) • 1) ∧
    (Matrix.compound 2 (A - (t : ℂ) • 1)).charpoly.roots.Nodup :=
  CompoundShift.exists_bounded_shift_simple_compound A original_simple
    (by decide : 2 ≤ 2) (by decide : 2 < 4)

private def weight (t : ℤ) (s : Finset (Fin 4)) : ℤ := ∏ i ∈ s, (labelsZ i - t)

private theorem cast_weight (t : ℤ) (s : Finset (Fin 4)) :
    (weight t s : ℂ) = ∏ i ∈ s, (v i - (t : ℂ)) := by
  simp only [weight, v, Int.cast_prod, Int.cast_sub]

private theorem det_shift (t : ℂ) :
    (A - t • 1).det = (1 - t) * (2 - t) * (3 - t) * (6 - t) := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal,
    Fin.prod_univ_four]
  norm_num [v, labelsZ, Pi.smul_apply, smul_eq_mul]

-- At zero all original eigenvalues are nonzero, but {0,3} and {1,2} both give 6.
example (i : Fin 4) : v i ≠ 0 :=
  Int.cast_ne_zero.mpr ((by decide : ∀ j : Fin 4, labelsZ j ≠ 0) i)

example : ¬ Function.Injective (fun s : Pair ↦ ∏ i ∈ s.val, (v i - 0)) := by
  let a : Pair := Set.powersetCard.ofCard (s := {0, 3}) (by decide)
  let b : Pair := Set.powersetCard.ofCard (s := {1, 2}) (by decide)
  have ha : weight 0 a.val = 6 := by decide
  have hb : weight 0 b.val = 6 := by decide
  have hab := congrArg (Int.cast : ℤ → ℂ) (ha.trans hb.symm)
  intro h
  exact (by decide : a.val ≠ b.val) (congrArg Subtype.val (h (by
    simpa only [cast_weight, Int.cast_zero] using hab)))

example : ¬ IsUnit (A - (1 : ℂ) • 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_shift]
  norm_num

-- Pair order: 01, 02, 03, 12, 13, 23. Check signed values, not just distinctness.
example : [weight 4 {0, 1}, weight 4 {0, 2}, weight 4 {0, 3},
    weight 4 {1, 2}, weight 4 {1, 3}, weight 4 {2, 3}] = [6, 3, -6, 2, -4, -2] := by decide

example : IsUnit (A - (4 : ℂ) • 1) ∧
    Function.Injective (fun s : Pair ↦ ∏ i ∈ s.val, (v i - 4)) := by
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_shift]
    norm_num
  · let pairs := (Finset.univ : Finset (Fin 4)).powersetCard 2
    have h : ∀ s ∈ pairs, ∀ t ∈ pairs, weight 4 s = weight 4 t → s = t := by decide
    have mem (s : Pair) : s.val ∈ pairs :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩
    intro s t hst
    apply Subtype.ext
    apply h s.val (mem s) t.val (mem t)
    apply Int.cast_injective (α := ℂ)
    simpa only [cast_weight, Int.cast_ofNat] using hst

-- At top degree the only two-element subset is univ: distinct products no longer force a unit.
example : let d : Fin 2 → ℂ := ![0, 1];
    ¬ IsUnit (Matrix.diagonal d) ∧
      Function.Injective (fun s : Set.powersetCard (Fin 2) 2 ↦ ∏ i ∈ s.val, d i) := by
  dsimp only
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  · intro s t _
    apply Subtype.ext
    exact (s.val.eq_univ_of_card (by simp)).trans (t.val.eq_univ_of_card (by simp)).symm

end CompoundShiftExamples

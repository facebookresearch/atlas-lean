/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PermutationSegmentOrthostochastic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A transposition and a relative three-cycle

The transposition fixing the third coordinate gives a real lift whose third diagonal entry
is one. Two different transpositions, although individually involutions, can have a relative
three-cycle and no complex lift at any interior parameter.
-/

open Matrix Equiv
namespace Matrix.PermutationSegment.Examples

private abbrev F := Fin 3
private def p : Perm F := Equiv.swap 0 1
private def q : Perm F := Equiv.swap 1 2
private noncomputable def O : Matrix F F ℝ := !![3 / 5, 4 / 5, 0; -4 / 5, 3 / 5, 0; 0, 0, 1]
private noncomputable def T : Matrix F F ℝ := !![9 / 25, 16 / 25, 0; 16 / 25, 9 / 25, 0; 0, 0, 1]
private lemma O_orthogonal : O * Oᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [O, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private lemma mix_T :
    (9 / 25 : ℝ) • (1 : Matrix F F ℝ) + (1 - 9 / 25 : ℝ) • p.permMatrix ℝ = T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, p, Equiv.swap_apply_def, Matrix.one_apply]

example : (∀ i j, O i j ^ 2 = T i j) ∧ O * Oᵀ = 1 ∧ O 2 2 = 1 := by
  refine ⟨?_, O_orthogonal, rfl⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [O, T]

-- Reversing one off-diagonal sign in the rotation is essential for this lift.
example : (3 / 5 : ℝ) * (4 / 5) + (4 / 5) * (3 / 5) ≠ 0 := by norm_num

private def hasU (A : Matrix F F ℝ) := ∃ W : Matrix F F ℂ,
  W * Wᴴ = 1 ∧ ∀ i j, Complex.normSq (W i j) = A i j
private def hasO (A : Matrix F F ℝ) := ∃ W : Matrix F F ℝ,
  W * Wᵀ = 1 ∧ ∀ i j, W i j ^ 2 = A i j

example : hasU T := by
  have hu := (segment_iff (1 : Perm F) p (9 / 25) (by norm_num) (by norm_num)).1
  rw [permMatrix_one, mix_T] at hu
  exact hu.mpr ⟨O, O_orthogonal, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [O, T]⟩

private lemma individual : p * p = 1 ∧ q * q = 1 := by decide
private lemma not_complementary : ¬∀ i j h k, p.permMatrix ℝ i j = 1 → p.permMatrix ℝ h k = 1 →
    q.permMatrix ℝ i k = 1 → q.permMatrix ℝ h j = 1 := by
  intro h
  have e := h (0 : F) 1 1 0 (by norm_num [p, Equiv.swap_apply_def])
    (by norm_num [p, Equiv.swap_apply_def]) (by norm_num [q, Equiv.swap_apply_def])
  norm_num [q, Equiv.swap_apply_def] at e

private lemma no_lift {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ¬hasU (t • p.permMatrix ℝ + (1 - t) • q.permMatrix ℝ) := by
  obtain ⟨uo, oc, cc, _⟩ := segment_iff p q t ht ht'
  exact fun hu ↦ not_complementary (cc.mp (oc.mp (uo.mp hu)))

-- The two excluded endpoints are feasible even though their open segment is not.
example : hasO (p.permMatrix ℝ) ∧ hasO (q.permMatrix ℝ) :=
  (segment_iff p q (1 / 2) (by norm_num) (by norm_num)).2.2.2

end Matrix.PermutationSegment.Examples

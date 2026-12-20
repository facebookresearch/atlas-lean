/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BlockKroneckerLinearization
import Mathlib.Tactic

noncomputable section
namespace BlockKroneckerTest
open Matrix Matrix.BlockKronecker Polynomial Finset
open scoped Matrix Polynomial BigOperators

-- With both wings absent the single body entry and its grade-one reversal remain.
example (a b : ℚ) :
    let A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℚ := fun _ _ ↦ a
    let D : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℚ := fun _ _ ↦ b
    pencil 0 1 0 1 A D (Sum.inr 0) (Sum.inr 0) = C a + X * C b ∧
    compressed 0 1 0 1 A D 0 0 = C a + X * C b ∧
    reflect 1 (pencil 0 1 0 1 A D (Sum.inr 0) (Sum.inr 0)) = C b + X * C a := by
  dsimp only
  have bare : pencil 0 1 0 1 (fun _ _ ↦ a) (fun _ _ ↦ b) (Sum.inr 0) (Sum.inr 0) =
      C a + X * C b := rfl
  rw [bare]; refine ⟨rfl, ?_, ?_⟩
  · simp [compressed]
  · rw [reflect_add, mul_comm X, reflect_C_mul, reflect_one_X, reflect_C]; ring

private abbrev A : Matrix (Fin 1 × Fin 1) (Fin 2 × Fin 1) ℚ := fun _ j ↦ ![1, 2] j.1

private abbrev D : Matrix (Fin 1 × Fin 1) (Fin 2 × Fin 1) ℚ := fun _ j ↦ ![1, 0] j.1

private abbrev K := pencil 1 1 0 1 A D

private abbrev E := (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)

private lemma scalarK : K.reindex E E = !![X + 1, 2; -1, X] := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j
  · change C (1 : ℚ) + X * C 1 = X + 1; simp [add_comm]
  · change C (2 : ℚ) + X * C 0 = 2; simp [map_ofNat]
  · change X * (0 : ℚ[X]) - 1 = -1; ring
  · change X * (1 : ℚ[X]) - 0 = X; ring

private lemma scalarQ : compressed 1 1 0 1 A D 0 0 = X ^ 2 + X + 2 := by
  norm_num [compressed, A, D, Fin.sum_univ_two, Fin.sum_univ_succ, map_ofNat]; ring

example : K.det = compressed 1 1 0 1 A D 0 0 := by
  rw [← det_reindex_self E K, scalarK, det_fin_two, scalarQ]; simp; ring

example : (K.map (reflect 1)).det = 1 + X + 2 * X ^ 2 := by
  rw [← det_reindex_self E (K.map (reflect 1))]
  change ((K.reindex E E).map (reflect 1)).det = _
  have e : reflect 1 (2 : ℚ[X]) = 2 * X := by
    simpa only [map_ofNat, pow_one] using reflect_C (2 : ℚ) 1
  rw [scalarK, det_fin_two]; simp [reflect_add, reflect_neg, e]; ring

-- A rank-deficient 2×3 example with both wings. Its polynomial has grade three but degree one.
private abbrev sparse : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℚ :=
  fun i j ↦ if i.1 = 1 ∧ i.2 = 0 ∧ j.2 = 0 then 1 else 0

private abbrev Q := compressed 1 3 1 2 sparse 0

private abbrev L := pencil 1 3 1 2 sparse 0

private lemma sparseQ : Q = !![X + 1, 0, 0; 0, 0, 0] := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> norm_num [Q, compressed, sparse,
    Fin.sum_univ_two, Fin.sum_univ_succ, add_comm]

private lemma sparseRev : Q.map (reflect 3) = !![X ^ 2 + X ^ 3, 0, 0; 0, 0, 0] := by
  rw [sparseQ]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [reflect_add, show reflect 3 (X : ℚ[X]) = X ^ 2 by simpa using (reflect_monomial 3 1
      (R := ℚ))]

example : UnimodularlyEquivalent L (fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℚ[X]) 0 0 !![X + 1, 0,
  0; 0, 0, 0]) ∧
    UnimodularlyEquivalent (L.map (reflect 1)) (fromBlocks (1 : Matrix (Fin 5)
      (Fin 5) ℚ[X]) 0 0 !![X ^ 2 + X ^ 3, 0, 0; 0, 0, 0]) := by
  obtain ⟨a, b, _⟩ := strong_linearization 1 3 1 2 sparse 0
  exact ⟨sparseQ ▸ a, sparseRev ▸ b⟩

end BlockKroneckerTest
end

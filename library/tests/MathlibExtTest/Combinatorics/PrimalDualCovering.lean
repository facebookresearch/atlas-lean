/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimalDualCovering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith

/-!
# Tests for primal–dual covering approximation

`MathlibExtTest.Combinatorics.PrimalDualCovering.mixedCoordinates` applies
`Combinatorics.CoveringLP.primalDual_guarantee` with positive and zero primal
and dual coordinates. The slackness inequalities fail at the inactive coordinates.
`MathlibExtTest.Combinatorics.PrimalDualCovering.integralityGap` checks that the
same covering instance has real optimum `1 / 2` and integer optimum `1`.
-/

namespace MathlibExtTest.Combinatorics.PrimalDualCovering

open Combinatorics.CoveringLP
open scoped Matrix

private theorem mixedCoordinates :
    (1 : ℝ) ≤ 1 ∧
    1 ≤ 4 * relaxationValue (Matrix.of ![![2, 1], ![1, 0]]) ![1, 0] ![1, 1] ∧
    4 * relaxationValue (Matrix.of ![![2, 1], ![1, 0]]) ![1, 0] ![1, 1] ≤
      4 * optimum (Matrix.of ![![2, 1], ![1, 0]]) ![1, 0] ![1, 1] ∧
    ¬ ((![1, 1] : Fin 2 → ℝ) 1 / 2 ≤
      ((Matrix.of ![![2, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
        ![1 / 4, 0]) 1) ∧
    ¬ (((Matrix.of ![![2, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        ![1, 0]) 1 ≤ 2 * (![1, 0] : Fin 2 → ℝ) 1) := by
  have h := primalDual_guarantee
    (Matrix.of ![![2, 1], ![1, 0]]) ![1, 0] ![1, 1]
    (by norm_num [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two])
    2 2 (by norm_num) (by norm_num) ![1, 0] ![1 / 4, 0]
    (by norm_num [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by norm_num [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two])
    (by norm_num [Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two])
    (by norm_num [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert h.1 using 1 <;> norm_num [dotProduct, Fin.sum_univ_two]
  · convert h.2.1 using 1 <;> norm_num [dotProduct, Fin.sum_univ_two]
  · convert h.2.2 using 1 <;> norm_num
  · norm_num [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem integralityGap :
    relaxationValue (Matrix.of ![![2, 1], ![1, 0]]) ![1, 0] ![1, 1] = (1 / 2 : ℝ) ∧
    optimum (Matrix.of ![![2, 1], ![1, 0]]) ![1, 0] ![1, 1] = (1 : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 0]]
  let b : Fin 2 → ℝ := ![1, 0]
  let c : Fin 2 → ℝ := ![1, 1]
  have hc : ∀ j, 0 ≤ c j := by norm_num [c, Fin.forall_fin_two]
  have h := primalDual_guarantee A b c
    (by norm_num [A, Fin.forall_fin_two])
    (by norm_num [b, Fin.forall_fin_two])
    (by norm_num [c, Fin.forall_fin_two])
    1 2 (by norm_num) (by norm_num) ![1, 0] ![1 / 2, 0]
    (by norm_num [A, b, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two])
    (by norm_num [Fin.forall_fin_two])
    (by norm_num [A, c, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two])
    (by norm_num [A, c, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two])
    (by norm_num [A, b, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two])
  have hbounded : BddBelow {v : ℝ | ∃ z : Fin 2 → ℝ,
      (∀ j, 0 ≤ z j) ∧ (∀ i, b i ≤ (A.mulVec z) i) ∧ v = c ⬝ᵥ z} := by
    refine ⟨0, ?_⟩
    rintro v ⟨z, hz, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hz j)
  have hupper : relaxationValue A b c ≤ 1 / 2 := by
    apply csInf_le hbounded
    refine ⟨![1 / 2, 0], ?_, ?_, ?_⟩ <;>
      norm_num [A, b, c, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hreal : relaxationValue A b c = 1 / 2 := by
    have hlower := h.2.1
    norm_num [b, dotProduct, Fin.sum_univ_two] at hlower
    linarith
  have hboundedInt : BddBelow {v : ℝ | ∃ z : Fin 2 → ℕ,
      (∀ i, b i ≤ (A.mulVec (fun j => (z j : ℝ))) i) ∧
        v = c ⬝ᵥ (fun j => (z j : ℝ))} := by
    refine ⟨0, ?_⟩
    rintro v ⟨z, _, rfl⟩
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc j) (Nat.cast_nonneg (z j))
  have hupperInt : optimum A b c ≤ 1 := by
    apply csInf_le hboundedInt
    refine ⟨![1, 0], ?_, ?_⟩ <;>
      norm_num [A, b, c, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hlowerInt : 1 ≤ optimum A b c := by
    apply le_csInf
      (s := {v : ℝ | ∃ z : Fin 2 → ℕ,
        (∀ i, b i ≤ (A.mulVec (fun j => (z j : ℝ))) i) ∧
          v = c ⬝ᵥ (fun j => (z j : ℝ))})
      ⟨c ⬝ᵥ ![1, 0], ![1, 0],
        by norm_num [A, b, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two], by norm_num [c, dotProduct, Fin.sum_univ_two]⟩
    rintro v ⟨z, hz, rfl⟩
    have hrow := hz 0
    norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow
    by_cases hzero : z 0 + z 1 = 0
    · have hz0 : z 0 = 0 := Nat.eq_zero_of_add_eq_zero_right hzero
      have hz1 : z 1 = 0 := Nat.eq_zero_of_add_eq_zero_left hzero
      norm_num [hz0, hz1] at hrow
    · have hsum : 1 ≤ z 0 + z 1 := Nat.one_le_iff_ne_zero.mpr hzero
      have hsumReal : ((1 : ℕ) : ℝ) ≤ ((z 0 + z 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsum
      simpa [c, dotProduct, Fin.sum_univ_two] using hsumReal
  exact ⟨hreal, le_antisymm hupperInt hlowerInt⟩

end MathlibExtTest.Combinatorics.PrimalDualCovering

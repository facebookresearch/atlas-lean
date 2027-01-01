/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.LocalNumericalRadius
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Linarith

/-! # Equality at a nonreal, nonzero quadratic value -/

open Matrix Complex WithLp
open MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open scoped ComplexConjugate

namespace LocalNumericalRadiusTest

private abbrev J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2 * I; 0, 0]
private noncomputable abbrev T := toEuclideanCLM (𝕜 := ℂ) J

private lemma form (v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (T v) v = v 0 * conj (2 * I * v 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]
  simp [J, dotProduct, Fin.sum_univ_two, RCLike.star_def]

private lemma radius : numericalRadius T ≤ 1 := by
  refine numericalRadius_le zero_le_one fun x hx ↦ ?_
  rw [form]; simp only [norm_mul, RCLike.norm_conj, Complex.norm_I, Complex.norm_ofNat, mul_one]
  have sq := x.norm_sq_eq; rw [hx, Fin.sum_univ_two] at sq
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

-- The global norm bound allows 4. Here the local bound is exactly 64/25, and it is attained.
example : ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧ inner ℂ (T v) v = -(24 / 25) * I ∧
    ‖T v‖ ^ 2 ≤ 64 / 25 ∧ ‖T v‖ ^ 2 = 64 / 25 := by
  let v : EuclideanSpace ℂ (Fin 2) := toLp 2 ![3 / 5, 4 / 5]
  have unit : ‖v‖ = 1 := by
    have h := v.norm_sq_eq; rw [Fin.sum_univ_two] at h
    norm_num [v, norm_div] at h
    change ‖v‖ = 1 ∨ ‖v‖ = -1 at h
    exact h.resolve_right (by linarith [norm_nonneg v])
  have q : inner ℂ (T v) v = -(24 / 25) * I := by
    rw [form]; norm_num [v, map_ofNat]; ring_nf
  have small : Real.sqrt (1 - ‖inner ℂ (T v) v‖ ^ 2) = 7 / 25 := by
    rw [q, norm_mul, norm_neg, norm_div, Complex.norm_I]
    norm_num
  have bound := norm_apply_sq_le_of_numericalRadius_le_one T radius v unit.le
  rw [small] at bound
  refine ⟨v, unit, q, by linarith, ?_⟩
  rw [(T v).norm_sq_eq, Fin.sum_univ_two]
  norm_num [v, T, J, toEuclideanCLM_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, norm_mul,
    norm_div]

end LocalNumericalRadiusTest

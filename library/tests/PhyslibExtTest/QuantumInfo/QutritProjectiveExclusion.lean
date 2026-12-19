/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QutritProjectiveExclusion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open Complex QutritExclusion
open scoped InnerProductSpace

namespace QutritExclusionExamples

local notation "Q" => Fin 3
local notation "E" => EuclideanSpace ℂ (Fin 3)

/-- Embed a real qutrit coordinate vector in the complex state space. -/
private def ket (v : Q → ℝ) : E := WithLp.toLp 2 (fun i ↦ (v i : ℂ))

private lemma innerKet (u v : Q → ℝ) :
    ⟪ket u, ket v⟫_ℂ = ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [ket, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Verify unit states and their exclusion test from the entries of a real equiangular family. -/
private lemma equalOverlap (u : Q → Q → ℝ) (r x : ℝ) (hr : r ≠ 0) (hx : r ^ 2 = x)
    (h : ∀ i j, u i 0 * u j 0 + u i 1 * u j 1 + u i 2 * u j 2 = if i = j then 1 else r) :
    (∀ i, ‖ket (u i)‖ = 1) ∧
      (∀ i j, i ≠ j → overlapSq (ket (u i)) (ket (u j)) = x) ∧
        (HasProjectiveExclusion (ket ∘ u) ↔ OverlapCondition x x x) := by
  have norm (i : Q) : ‖ket (u i)‖ = 1 := by
    have e := h i i
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simpa [ket, Complex.sq_norm, Complex.normSq_apply, sq] using e
  have nz (i j : Q) (e : i ≠ j) : ⟪ket (u i), ket (u j)⟫_ℂ ≠ 0 := by
    rw [innerKet, h, ite_eq_right e]; exact_mod_cast hr
  have m (i j : Q) (e : i ≠ j) : overlapSq (ket (u i)) (ket (u j)) = x := by
    rw [overlapSq, innerKet, h, ite_eq_right e]; simpa [Complex.normSq_apply, sq] using hx
  refine ⟨norm, m, ?_⟩
  simpa only [Function.comp_apply, m 0 1 (by decide), m 1 2 (by decide), m 0 2 (by decide)] using
    projective_exclusion_iff (ket ∘ u) norm nz

/-- The real trine, embedded in the first two qutrit coordinates. -/
private def trine : Q → Q → ℝ :=
  ![![1, 0, 0], ![-1 / 2, Real.sqrt 3 / 2, 0], ![-1 / 2, -(Real.sqrt 3 / 2), 0]]

-- The third coordinate vanishes, yet the ambient qutrit projective measurement exists.
example : (∀ i, trine i 2 = 0) ∧
    (∀ i j, i ≠ j → overlapSq (ket (trine i)) (ket (trine j)) = 1 / 4) ∧
    (3 * (1 / 4) + 2 * Real.sqrt ((1 / 4 : ℝ) ^ 3) = 1) ∧
    HasProjectiveExclusion (ket ∘ trine) := by
  have cert := equalOverlap trine (-1 / 2) (1 / 4) (by norm_num) (by norm_num) (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [trine] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  refine ⟨by intro i; fin_cases i <;> rfl, cert.2.1, by norm_num, cert.2.2.mpr ?_⟩
  norm_num [OverlapCondition]

/-- A strictly feasible triple: cyclic hollow columns with squared entries one and two thirds. -/
private def strictTriple : Q → Q → ℝ :=
  let a := Real.sqrt 3 / 3
  let b := Real.sqrt 6 / 3
  ![![0, a, b], ![b, 0, a], ![a, b, 0]]

example : (∀ i j, i ≠ j → overlapSq (ket (strictTriple i)) (ket (strictTriple j)) = 2 / 9) ∧
    (3 * (2 / 9) + 2 * Real.sqrt ((2 / 9 : ℝ) ^ 3) < 1) ∧
    HasProjectiveExclusion (ket ∘ strictTriple) := by
  let r := (Real.sqrt 3 / 3) * (Real.sqrt 6 / 3)
  have r2 : r ^ 2 = 2 / 9 := by norm_num [r, mul_pow, div_pow, Real.sq_sqrt]
  have cert := equalOverlap strictTriple r (2 / 9) (by dsimp [r]; positivity) r2 (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [strictTriple, r] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)])
  have lt : 3 * (2 / 9) + 2 * Real.sqrt ((2 / 9 : ℝ) ^ 3) < 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 / 9 : ℝ) ^ 3)]
  refine ⟨cert.2.1, lt, cert.2.2.mpr ?_⟩
  unfold OverlapCondition
  rw [pow_three] at lt
  linarith

/-- A triangular real Gram factor with constant off-diagonal inner product $1/\sqrt2$. -/
private def infeasibleTriple : Q → Q → ℝ :=
  let r := Real.sqrt 2 / 2
  ![![1, 0, 0], ![r, r, 0], ![r, 1 - r, Real.sqrt (1 - r ^ 2 - (1 - r) ^ 2)]]

example : (∀ i j, i ≠ j → overlapSq (ket (infeasibleTriple i)) (ket (infeasibleTriple j)) = 1 / 2) ∧
    ¬ HasProjectiveExclusion (ket ∘ infeasibleTriple) := by
  let r := Real.sqrt 2 / 2
  have r2 : r ^ 2 = 1 / 2 := by norm_num [r, div_pow, Real.sq_sqrt]
  have h : 0 ≤ 1 - r ^ 2 - (1 - r) ^ 2 := by
    have pos : 0 < r := by dsimp [r]; positivity
    nlinarith
  have cert := equalOverlap infeasibleTriple r (1 / 2) (by dsimp [r]; positivity) r2 (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [infeasibleTriple] <;>
      dsimp only [r] at * <;> nlinarith [Real.sq_sqrt h])
  refine ⟨cert.2.1, fun h ↦ ?_⟩
  have c := cert.2.2.mp h
  unfold OverlapCondition at c
  linarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (1 / 2) * (1 / 2))]

end QutritExclusionExamples

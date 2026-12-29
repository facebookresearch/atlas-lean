/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PolydiscTorusCubature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nine shared nodes and a two-node obstruction

At a nonreal point in the bidisc a single rule reproduces a mixed moment and a square
moment simultaneously. In one dimension, two unit-circle slots cannot reproduce degree
two at the origin, even if repeated nodes and arbitrary complex weights are allowed.
-/

open MvPolynomial Finset
namespace PolydiscCubature.Examples
private abbrev Coord := Fin 2
private abbrev Slot := Fin 2 → Fin 3
private noncomputable def t : Coord → ℂ := ![1 / 2, Complex.I / 3]
private lemma interior (i : Coord) : ‖t i‖ < 1 := by
  fin_cases i <;> norm_num [t, norm_div]

example : Fintype.card Slot = 9 ∧ ∃ (w : Slot → Coord → ℂ) (b : Slot → ℝ),
    Function.Injective w ∧ (∀ j i, ‖w j i‖ = 1) ∧ (∀ j, 0 < b j) ∧ (∑ j, b j) = 1 ∧
    (∑ j, (b j : ℂ) * (w j 0 * w j 1)) = Complex.I / 6 ∧
    (∑ j, (b j : ℂ) * (w j 0) ^ 2) = 1 / 4 := by
  obtain ⟨w, b, hi, hw, hb, hs, h⟩ := exists_positive_torus_rule (N := 2) t interior
  refine ⟨by norm_num [Fintype.card_fun], w, b, hi, hw, hb, hs, ?_, ?_⟩
  · let p : MvPolynomial Coord ℂ := X 0 * X 1
    have hp : p.totalDegree ≤ 2 := totalDegree_mul _ _ |>.trans (by simp)
    have e := (h p hp).symm
    simp only [p, map_mul, eval_X] at e
    rw [e]; norm_num [t]; ring
  · let p : MvPolynomial Coord ℂ := X 0 ^ 2
    have hp : p.totalDegree ≤ 2 := totalDegree_pow _ _ |>.trans (by simp)
    have e := (h p hp).symm
    simp only [p, map_pow, eval_X] at e
    rw [e]; norm_num [t]

private def twoAtOrigin := ∃ (x y a b : ℂ), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ a + b = 1 ∧
  a * x + b * y = 0 ∧ a * x ^ 2 + b * y ^ 2 = 0
private lemma no_two : ¬twoAtOrigin := by
  rintro ⟨x, y, a, b, hx, hy, h0, h1, h2⟩
  have nz (z : ℂ) (h : ‖z‖ = 1) : z ≠ 0 := by intro e; simp [e] at h
  apply mul_ne_zero (nz x hx) (nz y hy)
  linear_combination (x + y) * h1 - h2 - x * y * h0

end PolydiscCubature.Examples

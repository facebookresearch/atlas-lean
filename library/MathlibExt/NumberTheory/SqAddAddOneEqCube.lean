/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.NagellLjunggrenSolutionsOfConditions

/-! # Cubes of the form $u^2 \pm u + 1$ -/

namespace MetaMathlibExt

private theorem cube_cases {u v : ℤ} (h : u ^ 2 + u + 1 = v ^ 3) :
    u = -19 ∨ u = -1 ∨ u = 0 ∨ u = 18 := by
  by_cases hu : u = -1 ∨ u = 0
  · omega
  have hv : 1 < v := by
    apply (by decide : Odd 3).pow_lt_pow.mp
    rcases (show u ≤ -2 ∨ 1 ≤ u by omega) with h' | h' <;> nlinarith
  have hx : 1 < u.natAbs := by
    have h8 : (2 : ℤ) ^ 3 ≤ v ^ 3 := (by decide : Odd 3).pow_le_pow.mpr (by omega)
    have hne : u ≠ 1 := by rintro rfl; omega
    omega
  have sol := nagell_ljunggren_solutions_of_conditions u v 3 3 hx hv (by decide) (by decide)
    (by linear_combination (u - 1) * h) (by decide)
  simp only [Prod.mk.injEq] at sol
  omega

/-- **When $u^2 \pm u + 1$ is a cube.** For every integer $u$, $u^2 + u + 1$ is the cube of an
integer if and only if $u \in \{-19, -1, 0, 18\}$, and $u^2 - u + 1$ is the cube of an integer
if and only if $u \in \{-18, 0, 1, 19\}$.

Source: Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes
with Prime-Square Factors*, INTEGERS 25 (2025), Article A103, Lemma 3
(`integers-2025-A103-lem-3`). -/
public theorem sq_add_add_one_eq_cube_iff (u : ℤ) :
    ((∃ v : ℤ, u ^ 2 + u + 1 = v ^ 3) ↔ u = -19 ∨ u = -1 ∨ u = 0 ∨ u = 18) ∧
      ((∃ v : ℤ, u ^ 2 - u + 1 = v ^ 3) ↔ u = -18 ∨ u = 0 ∨ u = 1 ∨ u = 19) := by
  have plus (x : ℤ) : (∃ v : ℤ, x ^ 2 + x + 1 = v ^ 3) ↔
      x = -19 ∨ x = -1 ∨ x = 0 ∨ x = 18 := by
    constructor
    · rintro ⟨v, h⟩
      exact cube_cases h
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨7, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨7, by decide⟩
  refine ⟨plus u, ?_⟩
  rw [sub_eq_add_neg, ← neg_sq u, plus]
  omega

end MetaMathlibExt

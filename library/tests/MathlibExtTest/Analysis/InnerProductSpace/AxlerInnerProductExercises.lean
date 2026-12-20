/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.AxlerInnerProductExercises
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

open InnerProductInequalities Finset Set
open scoped InnerProductSpace

-- The complex witness: `1` and `i` satisfy the Pythagorean identity without being orthogonal.
example : ∃ f g : ℂ, ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 ∧ ⟪f, g⟫_ℂ ≠ 0 :=
  exists_complex_pythagorean_not_orthogonal

-- Axler, *Measure, Integration & Real Analysis*, §8A, Exercise 5, p. 221: Mathlib's equal-weight
-- Jensen inequality for the inverse function gives the bound and its equality case.
example {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    16 ≤ (a + b + c + d) * (1 / a + 1 / b + 1 / c + 1 / d) ∧
      ((a + b + c + d) * (1 / a + 1 / b + 1 / c + 1 / d) = 16 ↔ a = b ∧ b = c ∧ c = d) := by
  let v : Fin 4 → ℝ := ![a, b, c, d]
  have hv : ∀ i ∈ (univ : Finset (Fin 4)), v i ∈ Ioi (0 : ℝ) := by
    intro i _; fin_cases i <;> assumption
  have hw : ∀ i ∈ (univ : Finset (Fin 4)), 0 < (1 / 4 : ℝ) := by norm_num
  have hws : ∑ _ : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num
  have hj := strictConvexOn_zpow (m := -1) (by decide) (by decide)
  have hle := hj.convexOn.map_sum_le (w := fun _ ↦ (1 / 4 : ℝ)) (fun i hi ↦ (hw i hi).le) hws hv
  have heq := hj.map_sum_eq_iff_of_pos (w := fun _ ↦ (1 / 4 : ℝ)) hw hws hv
  have hS : 0 < a + b + c + d := by positivity
  have hsum : (∑ i, (1 / 4 : ℝ) • v i) = (a + b + c + d) / 4 := by
    simp [Fin.sum_univ_succ, v]; ring
  have hrec : (∑ i, (1 / 4 : ℝ) • v i ^ (-1 : ℤ)) = (1 / a + 1 / b + 1 / c + 1 / d) / 4 := by
    simp [Fin.sum_univ_succ, v, one_div]; ring
  rw [hsum, hrec, zpow_neg_one] at hle heq
  rw [inv_div, div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 4)] at hle
  rw [inv_div, div_eq_div_iff hS.ne' (by norm_num : (4 : ℝ) ≠ 0)] at heq
  refine ⟨by linarith [mul_comm (a + b + c + d) (1 / a + 1 / b + 1 / c + 1 / d)],
    ⟨fun H ↦ ?_, ?_⟩⟩
  · have H' := heq.mp (by linarith [mul_comm (a + b + c + d) (1 / a + 1 / b + 1 / c + 1 / d)])
    exact ⟨H' (j := 0) (mem_univ _) (k := 1) (mem_univ _),
      H' (j := 1) (mem_univ _) (k := 2) (mem_univ _),
      H' (j := 2) (mem_univ _) (k := 3) (mem_univ _)⟩
  · rintro ⟨rfl, rfl, rfl⟩; field_simp; ring

-- Axler, §8A, Exercise 6, p. 221: strict Jensen for the square on the whole line.
example {n : ℕ} (x : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j) :
    ((∑ i, x i) / n) ^ 2 < (∑ i, x i ^ 2) / n := by
  obtain ⟨i, j, hij⟩ := hx
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fin.pos i
  have h := (even_two.strictConvexOn_pow (by decide)).map_sum_lt
    (t := univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ inv_pos.mpr hn) (by simp [hn.ne']) (fun _ _ ↦ Set.mem_univ _)
    ⟨i, mem_univ _, j, mem_univ _, hij⟩
  simpa only [smul_eq_mul, ← mul_sum, div_eq_inv_mul] using h

-- Vectors of norm at most one in the real line, at the interior point `f = g = 1 / 2`.
example : √(1 - ‖(1 / 2 : ℝ)‖ ^ 2) * √(1 - ‖(1 / 2 : ℝ)‖ ^ 2) ≤ 1 - ‖⟪(1 / 2 : ℝ), 1 / 2⟫_ℝ‖ :=
  sqrt_one_sub_sq_mul_le (by norm_num) (by norm_num)

-- In `ℂ`, the vectors `1` and `i` have equal norms, so `‖s + t i‖ = ‖t + s i‖`.
example (s t : ℝ) : ‖(s : ℂ) • (1 : ℂ) + (t : ℂ) • Complex.I‖ =
    ‖(t : ℂ) • (1 : ℂ) + (s : ℂ) • Complex.I‖ :=
  (norm_eq_iff_norm_smul_add_smul_eq (𝕜 := ℂ) (1 : ℂ) Complex.I).mp (by simp) s t

-- The converse direction: the symmetry at `s = 1`, `t = 0` already forces equal norms.
example (f g : ℂ) (h : ∀ s t : ℝ, ‖(s : ℂ) • f + (t : ℂ) • g‖ = ‖(t : ℂ) • f + (s : ℂ) • g‖) :
    ‖f‖ = ‖g‖ :=
  (norm_eq_iff_norm_smul_add_smul_eq (𝕜 := ℂ) f g).mpr h

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AdaGrad
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# AdaGrad tests

Concrete checks on the reals. On `K = [-1, 1]` with the clamp as projection, the first step of
AdaGrad-Norm with `γ = 1`, `ε = 3` and the constant subgradient `1` moves `0` to `-1/2`; for the
linear loss `x ↦ x` and `D = 2`, the regret bound with `G = 1` is `2 √2 √T`. On the box `[0, 1]²`
with the sparse subgradient `(1, 0)`, diagonal AdaGrad never moves the second coordinate, and
its regret against the linear loss `x ↦ x 0` is at most `√2 √T`.
-/

open Finset Cslib.MachineLearning.AdaGrad

namespace CSLibExtTest.MachineLearning.AdaGrad

/-- Clamping to `[-1, 1]`. -/
private noncomputable def clamp (y : ℝ) : ℝ := max (-1) (min 1 y)

private theorem clamp_mem (y : ℝ) : clamp y ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem norm_clamp_sub_le (y : ℝ) (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    ‖clamp y - z‖ ≤ ‖y - z‖ := by
  obtain ⟨h1, h2⟩ := hz
  simp only [Real.norm_eq_abs, clamp]
  rcases le_total y (-1) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total y 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by norm_num), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- The first step of AdaGrad-Norm with `γ = 1`, `ε = 3` and the subgradient `1`:
`S_0 = 3 + 1 = 4`, so the point `0` moves to `clamp (0 - 1/2) = -1/2`. -/
example : adagradNormIter clamp (fun _ _ => (1 : ℝ)) 1 3 0 1 = -1 / 2 := by
  rw [adagradNormIter_succ, adagradNormIter_zero]
  have h4 : √(3 + ∑ s ∈ range (0 + 1), ‖(1 : ℝ)‖ ^ 2) = 2 := by
    rw [show (3 : ℝ) + ∑ s ∈ range (0 + 1), ‖(1 : ℝ)‖ ^ 2 = 2 ^ 2 by simp; norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num [clamp]

/-- AdaGrad-Norm on `[-1, 1]` against the linear loss `x ↦ x`, with `D = 2` and `ε = 0`: the regret
against every `u ∈ [-1, 1]` is at most `√2 · 1 · 2 · √T`. -/
example (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (T : ℕ) :
    ∑ t ∈ range T, (adagradNormIter clamp (fun _ _ => (1 : ℝ)) (2 / √2) 0 0 t - u) ≤
      √2 * 1 * 2 * √T := by
  have h := (adagradNorm_regret_le (K := Set.Icc (-1 : ℝ) 1) (proj := clamp) (x0 := 0)
    (g := fun _ _ => (1 : ℝ)) (f := fun _ x => x) clamp_mem norm_clamp_sub_le
    (fun t x _ y _ => by simp [RCLike.inner_apply]) (D := 2) (by norm_num)
    (fun x hx y hy => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    le_rfl ⟨by norm_num, by norm_num⟩ hu T).2 1 (fun _ _ _ => by simp)
  simpa using h

/-! ### Diagonal AdaGrad with a sparse subgradient -/

/-- The sparse subgradient `(1, 0)` of the linear loss `x ↦ x 0`. -/
private def sparse : ℕ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ => ![1, 0]

/-- The second coordinate never moves: its subgradient coordinates are all `0`. -/
example (γ : ℝ) (x0 : Fin 2 → ℝ) (hx0 : x0 ∈ Set.Icc (0 : Fin 2 → ℝ) 1) (t : ℕ) :
    diagonalAdaGradIter 0 1 sparse γ 0 x0 t 1 = x0 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [diagonalAdaGradIter_succ, ih]
    have h0 : (0 : Fin 2 → ℝ) 1 ≤ x0 1 := hx0.1 1
    have h1 : x0 1 ≤ (1 : Fin 2 → ℝ) 1 := hx0.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    simp [sparse, min_eq_right h1, max_eq_right h0]

/-- Diagonal AdaGrad on `[0, 1]²` against the linear loss `x ↦ x 0`, with `D = 1` and `ε = 0`:
the regret against every `u` in the box is at most `√2 · 1 · (√T + 0)`. -/
example (x0 u : Fin 2 → ℝ) (hx0 : x0 ∈ Set.Icc (0 : Fin 2 → ℝ) 1)
    (hu : u ∈ Set.Icc (0 : Fin 2 → ℝ) 1) (T : ℕ) :
    ∑ t ∈ range T, (diagonalAdaGradIter 0 1 sparse (1 / √2) 0 x0 t 0 - u 0) ≤
      √2 * 1 * √T := by
  have h := (diagonalAdaGrad_regret_le (l := 0) (r := 1) (g := sparse) (ε := 0)
    (f := fun _ x => x 0) (fun t x _ y _ => by simp [sparse, Fin.sum_univ_two])
    (D := 1) one_pos (fun i => by simp) le_rfl hx0 hu T).1
  simpa [sparse, Fin.sum_univ_two] using h

end CSLibExtTest.MachineLearning.AdaGrad

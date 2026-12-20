/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.AffineProductLogConcave
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for log-concavity of products of affine functions

* `x (1 - x)` on `[0, 1]`: positivity set `(0, 1)`, unique maximizer `1 / 2`.
* A constant product (all slopes zero) has every point as a maximizer, so the nonzero-slope
  hypothesis of `existsUnique_isMaxOn_affineProd` cannot be dropped.
* `x * x` is not concave on `[0, 1]`, while its logarithm is strictly concave on the positivity set
  `(0, 1]`: the results are about log-concavity, not concavity.
* The multiplicative form holds at a zero of the product.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.AffineProductLogConcave

open Set MathlibExt.Analysis.Convex.AffineProductLogConcave

/-- Intercepts and slopes of `x` and `1 - x`. -/
def u : Fin 2 → ℝ := ![0, 1]

/-- Slopes of `x` and `1 - x`. -/
def v : Fin 2 → ℝ := ![1, -1]

theorem affineProd_uv (x : ℝ) : affineProd u v x = x * (1 - x) := by
  unfold affineProd
  rw [Fin.prod_univ_two]
  change (0 + 1 * x) * (1 + -1 * x) = x * (1 - x)
  ring

example : affineProd u v (1 / 2) = 1 / 4 := by
  rw [affineProd_uv]
  norm_num

theorem nonneg_uv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ j, 0 ≤ u j + v j * x := by
  intro x hx j
  fin_cases j <;> simp [u, v] <;> linarith [hx.1, hx.2]

theorem positivitySet_uv : positivitySet u v (Icc 0 1) = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨-, h⟩
    have h0 := h 0
    have h1 := h 1
    norm_num [u, v] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0.le, h1.le⟩, fun j => ?_⟩
    fin_cases j <;> norm_num [u, v] <;> linarith

theorem isMaxOn_half : IsMaxOn (affineProd u v) (Icc 0 1) (1 / 2) := fun x _ => by
  simp only [mem_ofPred_eq, affineProd_uv]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- The unique maximizer of `x (1 - x)` on `[0, 1]` is `1 / 2`. -/
theorem maximizer_eq_half {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (affineProd u v) (Icc 0 1) θ) : θ = 1 / 2 := by
  obtain ⟨x, -, hx⟩ := existsUnique_isMaxOn_affineProd nonneg_uv
    (positivitySet_uv ▸ ⟨1 / 2, by norm_num⟩) 0 (by simp [v])
  exact (hx θ ⟨hθ, hmax⟩).trans (hx (1 / 2) ⟨by norm_num, isMaxOn_half⟩).symm

/-- Every maximizer is a point of positivity: `1 / 2 ∈ (0, 1)`. -/
example : (1 / 2 : ℝ) ∈ positivitySet u v (Icc 0 1) :=
  mem_positivitySet_of_isMaxOn nonneg_uv (positivitySet_uv ▸ ⟨1 / 2, by norm_num⟩)
    (by norm_num) isMaxOn_half

/-- Strict concavity of `log (x (1 - x))` on `(0, 1)`. -/
example : StrictConcaveOn ℝ (Ioo 0 1) (fun x => Real.log (affineProd u v x)) :=
  positivitySet_uv ▸ strictConcaveOn_log_affineProd (convex_Icc 0 1) u v 0 (by simp [v])

/-- **Negative control: zero slopes.** For the constant product `1` every point of `[0, 1]` is a
maximizer, so there is no unique maximizer. -/
theorem not_existsUnique_const :
    ¬ ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ IsMaxOn (affineProd ![(1 : ℝ)] ![0]) (Icc 0 1) x := by
  rintro ⟨x, -, hx⟩
  have hmax : ∀ y, IsMaxOn (affineProd ![(1 : ℝ)] ![0]) (Icc 0 1) y := fun y z _ => by
    simp [affineProd]
  have h0 := hx 0 ⟨by norm_num, hmax 0⟩
  have h1 := hx 1 ⟨by norm_num, hmax 1⟩
  norm_num [← h1] at h0

/-- **Log-concavity, not concavity.** `x * x` (slopes `1, 1`) is not concave on `[0, 1]`. -/
theorem not_concaveOn_sq : ¬ ConcaveOn ℝ (Icc 0 1) (affineProd ![(0 : ℝ), 0] ![1, 1]) := by
  intro h
  have := h.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  norm_num [affineProd, Fin.prod_univ_two] at this

/-- Its logarithm is strictly concave on the positivity set `(0, 1]`. -/
example : StrictConcaveOn ℝ (positivitySet ![(0 : ℝ), 0] ![1, 1] (Icc 0 1))
    (fun x => Real.log (affineProd ![(0 : ℝ), 0] ![1, 1] x)) :=
  strictConcaveOn_log_affineProd (convex_Icc 0 1) _ _ 0 (by simp)

/-- The multiplicative form at a zero of the product: `F 0 ^ (1/2) * F (1/2) ^ (1/2) ≤ F (1/4)`;
the left side is `0`. -/
example : affineProd u v 0 ^ (1 - 1 / 2 : ℝ) * affineProd u v (1 / 2) ^ (1 / 2 : ℝ) ≤
    affineProd u v ((1 - 1 / 2) * 0 + 1 / 2 * (1 / 2)) :=
  affineProd_rpow_mul_rpow_le (t := 1 / 2) (nonneg_uv 0 (by norm_num))
    (nonneg_uv (1 / 2) (by norm_num)) (by norm_num) (by norm_num)

example : affineProd u v 0 ^ (1 - 1 / 2 : ℝ) * affineProd u v (1 / 2) ^ (1 / 2 : ℝ) = 0 := by
  rw [affineProd_uv 0]
  norm_num

end MathlibExtTest.Analysis.Convex.AffineProductLogConcave

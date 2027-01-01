/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.PowerLawPeak

/-!
# Tests for the near-optimality dimension of a power-law peak

* When the semi-metric matches the peak (`β = α`), the dimension is `0`, on every domain.
* On the whole line, with `ℓ x y = |x - y|`: `-|x|` has dimension `0` and `-x ^ 2` has dimension
  `1/2`.
* On `[0, 1]`, with `ℓ x y = |x - y|` and the maximizer `0` on the boundary: `-x` has dimension `0`
  and `-x ^ 2` has dimension `1/2`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.PowerLawPeak

open Set Metric Module Cslib.MachineLearning.OptimisticOptimization

/-- The semi-metric `ℓ x y = |x - y|` on a set of reals. -/
noncomputable def absDist (K : Set ℝ) : SemiMetric K where
  toFun x y := |(x : ℝ) - y|
  nonneg' _ _ := abs_nonneg _
  symm' _ _ := abs_sub_comm _ _
  eq_zero_iff' x y := by rw [abs_eq_zero, sub_eq_zero, Subtype.ext_iff]

theorem absDist_eq (K : Set ℝ) (x y : K) : absDist K x y = 1 * ‖(x : ℝ) - y‖ ^ (1 : ℝ) := by
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs]
  rfl

/-- The whole line contains the closed ball of radius `ρ` at `0`. -/
theorem ball_univ (ρ : ℝ) : ∃ z, closedBall z (1 * ρ) ⊆ (univ : Set ℝ) ∩
    closedBall ((⟨0, mem_univ 0⟩ : (univ : Set ℝ)) : ℝ) ρ :=
  ⟨0, fun y hy => ⟨mem_univ y, by simpa using hy⟩⟩

/-- `[0, 1]` contains the closed ball of radius `ρ / 2` at `ρ / 2`, which lies within `ρ` of `0`,
for `0 < ρ ≤ 1`. -/
theorem ball_Icc {ρ : ℝ} (hρ : ρ ≤ 1) : ∃ z, closedBall z (1 / 2 * ρ) ⊆ Icc (0 : ℝ) 1 ∩
    closedBall ((⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) : ℝ) ρ := by
  refine ⟨ρ / 2, fun y hy => ?_⟩
  rw [Real.closedBall_eq_Icc] at hy
  obtain ⟨h1, h2⟩ := hy
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  change y ∈ closedBall (0 : ℝ) ρ
  rw [Real.closedBall_eq_Icc]
  constructor <;> linarith

/-- A semi-metric matching the peak, `β = α`, gives dimension `0`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {f : K → ℝ} {xs : K} {α L c₁ c₂ r₀ κ η : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hr₀ : 0 < r₀) (hκ : 0 < κ) (hη : 0 < η)
    (hnear : ∀ x : K, ‖(x : E) - xs‖ ≤ r₀ →
      c₁ * ‖(x : E) - xs‖ ^ α ≤ f xs - f x ∧ f xs - f x ≤ c₂ * ‖(x : E) - xs‖ ^ α)
    (hfar : ∀ x : K, r₀ ≤ ‖(x : E) - xs‖ → c₁ * r₀ ^ α ≤ f xs - f x)
    (hK : ∀ ρ, 0 < ρ → ρ ≤ r₀ → ∃ z, closedBall z (κ * ρ) ⊆ K ∩ closedBall (xs : E) ρ)
    (ℓ : SemiMetric K) (hℓ : ∀ x y : K, ℓ x y = L * ‖(x : E) - y‖ ^ α) :
    IsNearOptimalityDimension ℓ f η 0 := by
  simpa using isNearOptimalityDimension_powerLawPeak hα hα hL hc₁ hc₁₂ hr₀ hκ hη hnear hfar hK ℓ
    hℓ

/-- On the whole line, `-|x|` with `ℓ x y = |x - y|`: dimension `0`. -/
example {η : ℝ} (hη : 0 < η) :
    IsNearOptimalityDimension (absDist univ) (fun x => -|(x : ℝ)|) η 0 := by
  have h := isNearOptimalityDimension_powerLawPeak (f := fun x : (univ : Set ℝ) => -|(x : ℝ)|)
    (xs := ⟨0, mem_univ 0⟩) (c₁ := 1) (c₂ := 1)
    (r₀ := 1) (κ := 1) one_pos one_pos one_pos one_pos le_rfl one_pos one_pos hη
    (fun x _ => by simp [Real.norm_eq_abs])
    (fun x hx => by simp only [sub_zero, Real.norm_eq_abs] at hx; simp [hx])
    (fun ρ _ _ => ball_univ ρ) (absDist univ) (absDist_eq univ)
  simpa using h

/-- On the whole line, `-x ^ 2` with `ℓ x y = |x - y|`: dimension `1/2`. -/
example {η : ℝ} (hη : 0 < η) :
    IsNearOptimalityDimension (absDist univ) (fun x => -(x : ℝ) ^ 2) η (1 / 2) := by
  have h := isNearOptimalityDimension_powerLawPeak (f := fun x : (univ : Set ℝ) => -(x : ℝ) ^ 2)
    (xs := ⟨0, mem_univ 0⟩) (α := 2) (c₁ := 1)
    (c₂ := 1) (r₀ := 1) (κ := 1) two_pos one_pos one_pos one_pos le_rfl one_pos one_pos hη
    (fun x _ => by simp [Real.norm_eq_abs, sq_abs])
    (fun x hx => by
      simp only [sub_zero, Real.norm_eq_abs] at hx
      simpa [Real.rpow_two] using one_le_sq_iff_one_le_abs _ |>.2 hx)
    (fun ρ _ _ => ball_univ ρ) (absDist univ) (absDist_eq univ)
  convert h using 1
  rw [finrank_self]
  norm_num

/-- On `[0, 1]`, `-x` with `ℓ x y = |x - y|`, maximized at the boundary point `0`: dimension
`0`. -/
example {η : ℝ} (hη : 0 < η) :
    IsNearOptimalityDimension (absDist (Icc 0 1)) (fun x => -(x : ℝ)) η 0 := by
  have h := isNearOptimalityDimension_powerLawPeak (f := fun x : Icc (0 : ℝ) 1 => -(x : ℝ))
    (xs := ⟨0, by norm_num⟩) (c₁ := 1) (c₂ := 1)
    (r₀ := 1) (κ := 1 / 2) one_pos one_pos one_pos one_pos le_rfl one_pos (by norm_num) hη
    (fun x _ => by simp [Real.norm_eq_abs, abs_of_nonneg x.2.1])
    (fun x hx => by
      simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg x.2.1] at hx
      simpa using hx)
    (fun ρ _ hρ => ball_Icc hρ) (absDist (Icc 0 1)) (absDist_eq (Icc 0 1))
  simpa using h

/-- On `[0, 1]`, `-x ^ 2` with `ℓ x y = |x - y|`, maximized at the boundary point `0`: dimension
`1/2`. -/
example {η : ℝ} (hη : 0 < η) :
    IsNearOptimalityDimension (absDist (Icc 0 1)) (fun x => -(x : ℝ) ^ 2) η (1 / 2) := by
  have h := isNearOptimalityDimension_powerLawPeak (f := fun x : Icc (0 : ℝ) 1 => -(x : ℝ) ^ 2)
    (xs := ⟨0, by norm_num⟩) (α := 2) (c₁ := 1)
    (c₂ := 1) (r₀ := 1) (κ := 1 / 2) two_pos one_pos one_pos one_pos le_rfl one_pos
    (by norm_num) hη
    (fun x _ => by simp [Real.norm_eq_abs, sq_abs])
    (fun x hx => by
      simp only [sub_zero, Real.norm_eq_abs] at hx
      simpa [Real.rpow_two] using one_le_sq_iff_one_le_abs _ |>.2 hx)
    (fun ρ _ hρ => ball_Icc hρ) (absDist (Icc 0 1)) (absDist_eq (Icc 0 1))
  convert h using 1
  rw [finrank_self]
  norm_num

end CSLibExtTest.MachineLearning.OptimisticOptimization.PowerLawPeak

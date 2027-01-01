/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Real.Sqrt
public import MathlibExt.Analysis.Convex.OnlineGradientDescent

@[expose] public section

/-! # Projected subgradient method: the `D G / √T` rate

The projected subgradient method with constant step
`η = D / (G √T)` and the average of the pre-update iterates
`x₀, …, x_{T-1}` achieves
`f x̄ - f xstar ≤ D G / √T` for a convex objective with subgradients
bounded by `G` and `T ≥ 1`. The map `proj` is
nonexpansive and fixes the comparator `xstar`, with `‖x0 - xstar‖ ≤ D`.
No positivity of `D` or `G` is assumed: `0 ≤ G` and `0 ≤ D` follow from
the gradient and distance bounds, and when `D = 0` or `G = 0` the step
`D / (G √T)` is `0` (Lean's division convention) and the bound reads
`f x̄ ≤ f xstar`.
No minimizing property of `xstar` is assumed; choosing a minimizer gives
the optimization-gap interpretation. This is the deterministic core of
roadmap package ML-21 of the Atlas TCS canon roadmap (the stochastic
version takes expectations of the same one-step estimate).

The iterates are the projected online gradient descent iterates
`ogdIter` from `MathlibExt.Analysis.Convex.OnlineGradientDescent`, and
the rate is derived from its regret theorem `ogd_regret` with the
constant round cost `fun _ => f`; there is no second public iterator
definition. The subgradient hypothesis is quantified over every
comparison point `y`, so `g t x` is genuinely a subgradient of `f` at
`x`; it is specialized to the comparator `xstar` in the proof, as
`ogd_regret` requires.

Source: Stephen Boyd (with help from Jaehyun Park), *Subgradient Methods*,
EE364b notes, May 2014:
http://www.stanford.edu/class/ee364b/lectures/subgrad_method_notes.pdf
- Section 3.2, equation (1): the summed subgradient inequality.
- Section 3.3: constant step `α = R / (G √k)` and the `R G / √k` bound.
- Section 6: the projected update preserves the one-step distance bound.
The notes state a best-iterate guarantee. Here `D = R` and `T = k`;
applying Jensen to the summed inequality gives the averaged version,
with the comparator and nonexpansive-map assumptions stated above.
The notes' setting with `R > 0` and `G > 0` is the special case
`0 < D`, `0 < G` of the theorem here.
-/

open Finset

/-- Jensen for the uniform average, from a global subgradient. -/
private theorem sgd_jensen {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E}
    (hsub : ∀ x y : E, f x + @inner ℝ E _ (g x) (y - x) ≤ f y)
    (p : ℕ → E) {T : ℕ} (hT : 0 < T) :
    f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t)
      ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (p t) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hConvex : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have hx := mul_le_mul_of_nonneg_left (hsub z x) ha
    have hy := mul_le_mul_of_nonneg_left (hsub z y) hb
    have hz : a • (x - z) + b • (y - z) = 0 := by
      calc
        a • (x - z) + b • (y - z) = a • x + b • y - (a + b) • z := by
          simp only [smul_sub, add_smul]
          abel
        _ = 0 := by rw [hab, one_smul]; exact sub_self z
    have hi := congrArg (fun v => @inner ℝ E _ (g z) v) hz
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at hi
    simp only [smul_eq_mul]
    change f z ≤ a * f x + b * f y
    nlinarith [congrArg (fun c : ℝ => c * f z) hab]
  have h₀ : ∀ i ∈ Finset.range T, 0 ≤ (fun _ => (T : ℝ)⁻¹) i :=
    fun i _ => inv_nonneg.mpr hTpos.le
  have h₁ : ∑ i ∈ Finset.range T, (fun _ => (T : ℝ)⁻¹) i = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hTne]
  have hmem : ∀ i ∈ Finset.range T, (fun t => p t) i ∈ Set.univ :=
    fun i _ => Set.mem_univ _
  have h := hConvex.map_sum_le (t := Finset.range T) (w := fun _ => (T : ℝ)⁻¹)
    (p := fun t => p t) h₀ h₁ hmem
  simp only [← Finset.smul_sum] at h
  simp only [smul_eq_mul] at h
  exact h

/-- The `D G / √T` rate of the projected subgradient method: for a
convex objective with subgradients bounded by `G` (the subgradient
inequality quantified over every comparison point `y`), a
nonexpansive projection fixing `xstar`, and `‖x0 - xstar‖ ≤ D`, the
average `x̄` of `x₀, …, x_{T-1}` with step `η = D / (G √T)`
(so `x̄ = x0` when `T = 1`)
satisfies `f x̄ - f xstar ≤ D G / √T`. No positivity of `D` or `G` is
assumed; when `D = 0` or `G = 0` the step is `0` and the bound reads
`f x̄ ≤ f xstar`, and the case `0 < D`, `0 < G` is the cited setting.
For positive `D` and `G`, the summed objective bound is
`ogd_regret` at the constant round cost `fun _ => f`, with the
subgradient inequality specialized to `xstar`. -/
theorem sgd_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {proj : E → E} {f : E → ℝ} {g : ℕ → E → E} {D G : ℝ}
    (hproj : ∀ u v, ‖proj u - proj v‖ ≤ ‖u - v‖)
    (xstar : E) (hprojstar : proj xstar = xstar)
    (hsub : ∀ (t : ℕ) (x y : E), f x + @inner ℝ E _ (g t x) (y - x) ≤ f y)
    (hg : ∀ (t : ℕ) (x : E), ‖g t x‖ ≤ G)
    (x0 : E) (hdist : ‖x0 - xstar‖ ≤ D) {T : ℕ} (hT : 0 < T) :
    f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, ogdIter proj g (D / (G * Real.sqrt T)) x0 t)
      - f xstar ≤ D * G / Real.sqrt T := by
  have hG0 : (0 : ℝ) ≤ G := le_trans (norm_nonneg _) (hg 0 x0)
  have hDnn : (0 : ℝ) ≤ D := le_trans (norm_nonneg _) hdist
  -- `G = 0`: every subgradient vanishes, so `f` is minimized at every point.
  rcases hG0.eq_or_lt with rfl | hG
  · have hg0 : ∀ t x, g t x = 0 := fun t x => norm_le_zero_iff.mp (hg t x)
    have h := hsub 0 ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
      ogdIter proj g (D / (0 * Real.sqrt T)) x0 t) xstar
    rw [hg0, inner_zero_left, add_zero] at h
    rw [mul_zero, zero_div]
    linarith
  -- `D = 0`: `x0 = xstar`, the step is `0`, and every iterate is `xstar`.
  rcases hDnn.eq_or_lt with rfl | hD
  · have hx0 : x0 = xstar := sub_eq_zero.mp (norm_le_zero_iff.mp hdist)
    have hit : ∀ t, ogdIter proj g 0 x0 t = xstar := by
      intro t
      induction t with
      | zero => exact hx0
      | succ t ih => simp only [ogdIter, ih, zero_smul, sub_zero, hprojstar]
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    rw [zero_div, zero_mul, zero_div]
    simp only [hit, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hTne, one_smul, sub_self, le_refl]
  set η : ℝ := D / (G * Real.sqrt T) with hηdef
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hsqrt_ne : Real.sqrt T ≠ 0 := ne_of_gt hsqrt_pos
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hGne : G ≠ 0 := ne_of_gt hG
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hD (mul_pos hG hsqrt_pos)
  have h2η : (0 : ℝ) < 2 * η := mul_pos (by norm_num) hη
  have hηG : η * G * Real.sqrt T = D := by
    rw [hηdef]
    have hgne : G * Real.sqrt T ≠ 0 := mul_ne_zero hGne hsqrt_ne
    calc D / (G * Real.sqrt T) * G * Real.sqrt T
        = D / (G * Real.sqrt T) * (G * Real.sqrt T) := by ring
      _ = D := div_mul_cancel₀ D hgne
  have hsqT : (Real.sqrt T) ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
  have hηsq : η ^ 2 * G ^ 2 * (T : ℝ) = D ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hηG
    rw [mul_pow, mul_pow, hsqT] at h
    linear_combination h
  -- The norm-nonexpansiveness hypothesis is `LipschitzWith 1 proj`, the
  -- form `ogd_regret` takes.
  have hLip : LipschitzWith 1 proj := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    have h := hproj u v
    rw [dist_eq_norm, dist_eq_norm]
    simpa using h
  -- Specialize the quantified subgradient inequality to `xstar`.
  have hsub_star : ∀ (t : ℕ) (x : E),
      (fun _ => f) t x + @inner ℝ E _ (g t x) (xstar - x) ≤ (fun _ => f) t xstar :=
    fun t x => hsub t x xstar
  have hreg : (∑ t ∈ Finset.range T, (f (ogdIter proj g η x0 t) - f xstar)) ≤
      ‖x0 - xstar‖ ^ 2 / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range T, ‖g t (ogdIter proj g η x0 t)‖ ^ 2 :=
    ogd_regret (f := fun _ => f) hη hLip xstar hprojstar hsub_star x0 T
  have hgsum : (∑ t ∈ Finset.range T, ‖g t (ogdIter proj g η x0 t)‖ ^ 2)
      ≤ (T : ℝ) * G ^ 2 := by
    have h1 : ∀ t ∈ Finset.range T, ‖g t (ogdIter proj g η x0 t)‖ ^ 2 ≤ G ^ 2 := by
      intro t _
      exact sq_le_sq' (le_trans (neg_nonpos.mpr hG0) (norm_nonneg _)) (hg t _)
    calc ∑ t ∈ Finset.range T, ‖g t (ogdIter proj g η x0 t)‖ ^ 2
        ≤ ∑ _t ∈ Finset.range T, G ^ 2 := Finset.sum_le_sum h1
      _ = (T : ℝ) * G ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hD0 : ‖x0 - xstar‖ ^ 2 ≤ D ^ 2 :=
    sq_le_sq' (le_trans (neg_nonpos.mpr hD.le) (norm_nonneg _)) hdist
  have hEq : D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2) = D * G * Real.sqrt T := by
    have hηne : η ≠ 0 := ne_of_gt hη
    field_simp
    linear_combination hηsq - 2 * D * hηG
  have hS_DG : (∑ t ∈ Finset.range T, (f (ogdIter proj g η x0 t) - f xstar))
      ≤ D * G * Real.sqrt T := by
    have h1 : ‖x0 - xstar‖ ^ 2 / (2 * η) ≤ D ^ 2 / (2 * η) := by gcongr
    have h2 : (η / 2) * ∑ t ∈ Finset.range T, ‖g t (ogdIter proj g η x0 t)‖ ^ 2
        ≤ (η / 2) * ((T : ℝ) * G ^ 2) := by gcongr
    calc (∑ t ∈ Finset.range T, (f (ogdIter proj g η x0 t) - f xstar))
        ≤ ‖x0 - xstar‖ ^ 2 / (2 * η) +
            (η / 2) * ∑ t ∈ Finset.range T, ‖g t (ogdIter proj g η x0 t)‖ ^ 2 := hreg
      _ ≤ D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2) := add_le_add h1 h2
      _ = D * G * Real.sqrt T := hEq
  have hJ := sgd_jensen (hsub 0) (fun t => ogdIter proj g η x0 t) hT
  have havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (ogdIter proj g η x0 t) - f xstar
      = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (ogdIter proj g η x0 t) - f xstar) := by
    have hTc : (T : ℝ)⁻¹ * ((T : ℝ) * f xstar) = f xstar := by
      rw [← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub, hTc]
  have hmul := mul_le_mul_of_nonneg_left hS_DG (inv_nonneg.mpr hTpos.le)
  have hlast : (T : ℝ)⁻¹ * (D * G * Real.sqrt T) = D * G / Real.sqrt T := by
    have hss : Real.sqrt T * Real.sqrt T = (T : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg T)
    have hinv : (T : ℝ)⁻¹ * (T : ℝ) = 1 := inv_mul_cancel₀ hTne
    rw [eq_div_iff hsqrt_ne]
    calc (T : ℝ)⁻¹ * (D * G * Real.sqrt T) * Real.sqrt T
        = (T : ℝ)⁻¹ * (D * G * (Real.sqrt T * Real.sqrt T)) := by ring
      _ = (T : ℝ)⁻¹ * (D * G * (T : ℝ)) := by rw [hss]
      _ = D * G * ((T : ℝ)⁻¹ * (T : ℝ)) := by ring
      _ = D * G := by rw [hinv, mul_one]
  calc f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, ogdIter proj g η x0 t) - f xstar
      ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (ogdIter proj g η x0 t) - f xstar :=
        sub_le_sub_right hJ (f xstar)
    _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (ogdIter proj g η x0 t) - f xstar) := havg
    _ ≤ (T : ℝ)⁻¹ * (D * G * Real.sqrt T) := hmul
    _ = D * G / Real.sqrt T := hlast

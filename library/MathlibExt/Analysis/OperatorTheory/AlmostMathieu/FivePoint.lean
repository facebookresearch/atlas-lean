/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# A maximum principle for five points on a circle

If a holomorphic function on a disc centred near the real axis is bounded by `A` on the boundary
circle and by `B ≤ A` on the part of the circle away from the real axis, then its value at the
centre is at most `A ^ (1 / 5) * B ^ (4 / 5)`.
-/

@[expose] public section

open Filter Topology Complex Set Metric

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/- A nontrivial fifth root of unity is not close to the real axis. -/
private theorem one_third_le_im_sq_of_pow_five {ζ : ℂ} (h5 : ζ ^ 5 = 1) (h1 : ζ ≠ 1) :
    1 / 3 ≤ ζ.im ^ 2 := by
  have hn : ‖ζ‖ = 1 := by
    have h2 : ‖ζ‖ ^ 5 = 1 := by rw [← norm_pow, h5, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h2
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h2 := Complex.sq_norm ζ
    rw [hn, Complex.normSq_apply] at h2
    nlinarith
  have hconj : (starRingEnd ℂ) ζ = ζ ^ 4 := by
    have h2 : ζ * (starRingEnd ℂ) ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    have h3 : ζ ≠ 0 := by
      rintro rfl
      norm_num at h5
    apply mul_left_cancel₀ h3
    rw [h2, ← pow_succ', h5]
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have h2 : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
      linear_combination h5
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)
  have hquad : (ζ + ζ ^ 4) ^ 2 + (ζ + ζ ^ 4) - 1 = 0 := by
    linear_combination hsum + (2 + ζ ^ 3) * h5
  have h2c : ζ + ζ ^ 4 = ((2 * ζ.re : ℝ) : ℂ) := by
    rw [← hconj, Complex.add_conj]
  rw [h2c] at hquad
  have hc : (2 * ζ.re) ^ 2 + (2 * ζ.re) - 1 = 0 := by exact_mod_cast hquad
  nlinarith [sq_nonneg (ζ.re + 5 / 6), sq_nonneg (ζ.re)]

/- Two different vertices of a regular pentagon of radius `r` centred at distance at most
`r / 10` from the real axis are not both within `r / 10` of the real axis. -/
private theorem not_two_near_real {w ζ : ℂ} {r t : ℝ} (hr : 0 < r) (hw : ‖w‖ = r)
    (ht : |t| ≤ r / 10) (h5 : ζ ^ 5 = 1) (h1 : ζ ≠ 1) (ha : |t + w.im| < r / 10)
    (hb : |t + (w * ζ).im| < r / 10) : False := by
  have hs := one_third_le_im_sq_of_pow_five h5 h1
  have hn : ‖ζ‖ = 1 := by
    have h2 : ‖ζ‖ ^ 5 = 1 := by rw [← norm_pow, h5, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h2
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h2 := Complex.sq_norm ζ
    rw [hn, Complex.normSq_apply] at h2
    nlinarith
  have hwsq : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    have h2 := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h2
    nlinarith
  rw [Complex.mul_im] at hb
  rw [abs_lt] at ha hb
  rw [abs_le] at ht
  have h3 : |w.im| ≤ r / 5 := abs_le.mpr ⟨by linarith [ha.1, ht.2], by linarith [ha.2, ht.1]⟩
  have h4 : |w.re * ζ.im + w.im * ζ.re| ≤ r / 5 :=
    abs_le.mpr ⟨by linarith [hb.1, ht.2], by linarith [hb.2, ht.1]⟩
  have h5' : |ζ.re| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h6 : |w.re * ζ.im| ≤ 2 * r / 5 := by
    calc |w.re * ζ.im| = |(w.re * ζ.im + w.im * ζ.re) - w.im * ζ.re| := by ring_nf
      _ ≤ |w.re * ζ.im + w.im * ζ.re| + |w.im * ζ.re| := abs_sub _ _
      _ ≤ r / 5 + r / 5 * 1 := by
          rw [abs_mul w.im]
          gcongr
      _ = 2 * r / 5 := by ring
  have h7 : (w.re * ζ.im) ^ 2 ≤ (2 * r / 5) ^ 2 := by
    rw [← sq_abs]
    gcongr
  have h8 : w.im ^ 2 ≤ (r / 5) ^ 2 := by
    rw [← sq_abs]
    gcongr
  have h9 : w.re ^ 2 * (1 / 3) ≤ w.re ^ 2 * ζ.im ^ 2 := by gcongr
  have hr2 : 0 < r ^ 2 := by positivity
  nlinarith

/-- **Five-point maximum principle.** Let `f` be continuous on the closed disc of radius `r > 0`
centred at `z₀` and holomorphic in its interior, where `|Im z₀| ≤ r / 10`, and let `0 ≤ B ≤ A`. If
`‖f ζ‖ ≤ A` on the boundary circle and `‖f ζ‖ ≤ B` at all its points with `|Im ζ| ≥ r / 10`, then
`‖f z₀‖ ^ 5 ≤ A * B ^ 4`. -/
theorem norm_pow_five_le {f : ℂ → ℂ} {z₀ : ℂ} {r A B : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball z₀ r)) (hz₀ : |z₀.im| ≤ r / 10) (hB0 : 0 ≤ B) (hBA : B ≤ A)
    (hA : ∀ ζ ∈ sphere z₀ r, ‖f ζ‖ ≤ A)
    (hB : ∀ ζ ∈ sphere z₀ r, r / 10 ≤ |ζ.im| → ‖f ζ‖ ≤ B) : ‖f z₀‖ ^ 5 ≤ A * B ^ 4 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * I / (5 : ℕ)) with hω
  have hprim : IsPrimitiveRoot ω 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hωn : ‖ω‖ = 1 := hprim.norm'_eq_one (by norm_num)
  have hA0 : 0 ≤ A := hB0.trans hBA
  let F : ℂ → ℂ := fun w ↦ ∏ j ∈ Finset.range 5, f (z₀ + w * ω ^ j)
  have hmaps : ∀ j : ℕ, MapsTo (fun w : ℂ ↦ z₀ + w * ω ^ j) (ball 0 r) (ball z₀ r) := by
    intro j w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, hωn, one_pow, mul_one]
    exact hw
  have hFd : DiffContOnCl ℂ F (ball 0 r) := by
    have h1 : ∀ j ∈ Finset.range 5,
        DiffContOnCl ℂ (fun w : ℂ ↦ f (z₀ + w * ω ^ j)) (ball 0 r) := by
      intro j _
      have h2 : DiffContOnCl ℂ (fun w : ℂ ↦ z₀ + w * ω ^ j) (ball 0 r) :=
        (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ z₀ + w * ω ^ j)).diffContOnCl
      exact hf.comp h2 (hmaps j)
    refine ⟨?_, ?_⟩
    · exact DifferentiableOn.fun_finsetProd fun j hj ↦ (h1 j hj).differentiableOn
    · exact continuousOn_finsetProd _ fun j hj ↦ (h1 j hj).continuousOn
  have hF0 : F 0 = f z₀ ^ 5 := by simp [F]
  have hbound : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖F w‖ ≤ A * B ^ 4 := by
    intro w hw
    rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hw
    have hmem : ∀ j : ℕ, z₀ + w * ω ^ j ∈ sphere z₀ r := by
      intro j
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, hωn, one_pow,
        mul_one, hw]
    simp only [F]
    rw [norm_prod]
    by_cases hbad : ∃ j ∈ Finset.range 5, |(z₀ + w * ω ^ j).im| < r / 10
    · obtain ⟨j₀, hj₀, hj₀'⟩ := hbad
      rw [← Finset.mul_prod_erase _ _ hj₀]
      have h2 : ∏ j ∈ (Finset.range 5).erase j₀, ‖f (z₀ + w * ω ^ j)‖ ≤ B ^ 4 := by
        have h3 : ((Finset.range 5).erase j₀).card = 4 := by
          rw [Finset.card_erase_of_mem hj₀, Finset.card_range]
        rw [← h3, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j hj ↦ ?_)
        rw [Finset.mem_erase, Finset.mem_range] at hj
        rw [Finset.mem_range] at hj₀
        apply hB _ (hmem j)
        by_contra hcon
        push Not at hcon
        have hne : ω ^ j ≠ ω ^ j₀ := fun h ↦ hj.1 (hprim.pow_inj hj.2 hj₀ h)
        have hω0 : ω ^ j₀ ≠ 0 := pow_ne_zero _ (hprim.ne_zero (by norm_num))
        refine not_two_near_real (w := w * ω ^ j₀) (ζ := ω ^ j / ω ^ j₀) hr
          (by rw [norm_mul, norm_pow, hωn, one_pow, mul_one, hw]) hz₀ ?_ ?_ ?_ ?_
        · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm j₀, pow_mul, pow_mul,
            hprim.pow_eq_one]
          simp
        · intro h
          exact hne ((div_eq_one_iff_eq hω0).mp h)
        · simpa using hj₀'
        · have h4 : w * ω ^ j₀ * (ω ^ j / ω ^ j₀) = w * ω ^ j := by field_simp
          rw [h4]
          simpa using hcon
      exact mul_le_mul (hA _ (hmem j₀)) h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hA0
    · push Not at hbad
      calc ∏ j ∈ Finset.range 5, ‖f (z₀ + w * ω ^ j)‖ ≤ ∏ j ∈ Finset.range 5, B :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hB _ (hmem j) (hbad j hj)
        _ = B * B ^ 4 := by rw [Finset.prod_const, Finset.card_range]; ring
        _ ≤ A * B ^ 4 := by gcongr
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hFd hbound
    (subset_closure (mem_ball_self hr))
  rwa [hF0, norm_pow] at h

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu

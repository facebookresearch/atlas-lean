/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.RotationAverage
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Tactic.Linarith

/-!
# Pull-back by the exponential function

For a function `G` on `ℂ` and `r > 0` the function `P ↦ G (r * exp P)` is `2πi`-periodic. This
file compares its integrals over boxes and discs with circle averages of `G`, and its zeros and
poles with those of `G`.
-/

@[expose] public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn
open scoped ComplexConjugate

namespace ValueDistribution

/-- The pull-back of `G` by the map `P ↦ r * exp P`. -/
noncomputable def expPull {α : Type*} (G : ℂ → α) (r : ℝ) (P : ℂ) : α := G (r * Complex.exp P)

theorem expPull_add_two_pi_mul_I {α : Type*} (G : ℂ → α) (r : ℝ) (P : ℂ) (n : ℤ) :
    expPull G r (P + n * (2 * π * Complex.I)) = expPull G r P := by
  simp only [expPull, Complex.exp_periodic.int_mul n P]

section order

variable {G : ℂ → ℂ} {r : ℝ}

theorem analyticAt_expPull_id (r : ℝ) (P : ℂ) :
    AnalyticAt ℂ (fun P ↦ (r : ℂ) * Complex.exp P) P := by fun_prop

theorem meromorphic_expPull (hG : Meromorphic G) (r : ℝ) : Meromorphic (expPull G r) :=
  fun P ↦ (hG _).comp_analyticAt (analyticAt_expPull_id r P)

theorem meromorphicOrderAt_expPull (hr : 0 < r) (P : ℂ) :
    meromorphicOrderAt (expPull G r) P = meromorphicOrderAt G (r * Complex.exp P) := by
  have h1 : HasDerivAt (fun P ↦ (r : ℂ) * Complex.exp P) (r * Complex.exp P) P :=
    (Complex.hasDerivAt_exp P).const_mul _
  refine meromorphicOrderAt_comp_of_deriv_ne_zero (f := G)
    (g := fun P ↦ (r : ℂ) * Complex.exp P) (analyticAt_expPull_id r P) ?_
  rw [h1.deriv]
  exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)

theorem divisor_expPull (hG : Meromorphic G) (hr : 0 < r) (P : ℂ) :
    divisor (expPull G r) univ P = divisor G univ (r * Complex.exp P) := by
  rw [divisor_apply (fun z _ ↦ meromorphic_expPull hG r z) (mem_univ P),
    divisor_apply (fun z _ ↦ hG z) (mem_univ _), meromorphicOrderAt_expPull hr]

end order

/-- The strip index of a point: the number of periods below it. -/
noncomputable def stripIndex (P : ℂ) : ℤ := ⌊P.im / (2 * π)⌋

theorem stripIndex_mem {R : ℝ} {P : ℂ} (hP : ‖P‖ ≤ R) : stripIndex P ∈ Finset.Icc (-⌈R⌉) ⌈R⌉ := by
  have h1 := abs_le.1 ((Complex.abs_im_le_norm P).trans hP)
  have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hR : 0 ≤ R := (norm_nonneg P).trans hP
  have hc := Int.le_ceil R
  rw [Finset.mem_Icc, stripIndex, Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [h1.1]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [h1.2]

theorem im_sub_stripIndex_mem (P : ℂ) : P.im - stripIndex P * (2 * π) ∈ Ico 0 (2 * π) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h3 := Int.floor_le (P.im / (2 * π))
  have h4 := Int.lt_floor_add_one (P.im / (2 * π))
  rw [le_div_iff₀ h2π] at h3
  rw [div_lt_iff₀ h2π] at h4
  exact ⟨by rw [stripIndex]; linarith, by rw [stripIndex]; linarith⟩

-- On points with the same strip index, `P ↦ r * exp P` is injective.
theorem eq_of_stripIndex_eq {r : ℝ} (hr : 0 < r) {P Q : ℂ}
    (h : (r : ℂ) * Complex.exp P = r * Complex.exp Q) (hPQ : stripIndex P = stripIndex Q) :
    P = Q := by
  have h1 : Complex.exp P = Complex.exp Q :=
    mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 := im_sub_stripIndex_mem P
  have h3 := im_sub_stripIndex_mem Q
  rw [hPQ] at h2
  have h4 : P.im = Q.im + n * (2 * π) := by
    rw [hn]
    simp
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h5 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [h2.2, h3.1]
  have h6 : (-1 : ℝ) * (2 * π) < n * (2 * π) := by linarith [h2.1, h3.2]
  have h7 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h5 h2π.le
  have h8 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right h6 h2π.le
  have h9 : n = 0 := by
    have h10 : n < 1 := by exact_mod_cast h7
    have h11 : -1 < n := by exact_mod_cast h8
    omega
  rw [hn, h9]
  simp

/-- An upper bound for the number of distinct strip indices on the closed disc `‖P‖ ≤ R`. -/
noncomputable def stripCount (R : ℝ) : ℝ := (Finset.Icc (-⌈R⌉) ⌈R⌉).card

theorem stripCount_nonneg (R : ℝ) : 0 ≤ stripCount R := Nat.cast_nonneg _

-- Sums over the points of a disc in the exponential coordinate are bounded by sums in the original
-- coordinate.
theorem sum_expPull_le {r R : ℝ} (hr : 0 < r) {S S' : Finset ℂ} {d : ℂ → ℝ} (hd : ∀ z, 0 ≤ d z)
    (hS : ∀ u ∈ S, ‖u‖ ≤ R) (hSS : ∀ u ∈ S, d (r * Complex.exp u) ≠ 0 →
      (r : ℂ) * Complex.exp u ∈ S') :
    ∑ u ∈ S, d (r * Complex.exp u) ≤ stripCount R * ∑ z ∈ S', d z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun u hu ↦ stripIndex_mem (hS u hu)), stripCount,
    ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
  have h1 : ∑ u ∈ S with stripIndex u = j, d (r * Complex.exp u) =
      ∑ u ∈ S with stripIndex u = j ∧ d (r * Complex.exp u) ≠ 0, d (r * Complex.exp u) := by
    rw [← Finset.filter_filter]
    refine (Finset.sum_filter_ne_zero _).symm
  rw [h1, ← Finset.sum_image (f := d) (g := fun u : ℂ ↦ (r : ℂ) * Complex.exp u)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ ↦ hd z
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_filter] at hu
    exact hSS u hu.1 hu.2.2
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    exact eq_of_stripIndex_eq hr huv (hu.2.1.trans hv.2.1.symm)

/-- The box `[a, b] × [0, 2π]` in the complex plane. -/
noncomputable def box (a b : ℝ) : Set ℂ := Icc a b ×ℂ Icc 0 (2 * π)

theorem mem_box {a b : ℝ} {P : ℂ} : P ∈ box a b ↔ P.re ∈ Icc a b ∧ P.im ∈ Icc 0 (2 * π) := by
  rw [box, Complex.mem_reProdIm]

theorem measurableSet_box (a b : ℝ) : MeasurableSet (box a b) := by
  have h1 : box a b = Complex.re ⁻¹' Icc a b ∩ Complex.im ⁻¹' Icc 0 (2 * π) := by
    ext P
    rw [mem_box]
    rfl
  rw [h1]
  exact (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Icc)

theorem box_subset_closedBall {a b S : ℝ} (ha : -S ≤ a) (hb : b ≤ S) :
    box a b ⊆ closedBall 0 (S + 2 * π) := by
  intro P hP
  rw [mem_box] at hP
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im P).trans (add_le_add (abs_le.2 ⟨?_, ?_⟩) ?_)
  · exact ha.trans hP.1.1
  · exact hP.1.2.trans hb
  · rw [abs_of_nonneg hP.2.1]
    exact hP.2.2

-- Fubini's theorem on boxes.
theorem setIntegral_box {f : ℂ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (box a b)) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ θ in 0..2 * π, f (s + θ * Complex.I)) volume a b ∧
      ∫ P in box a b, f P = ∫ s in a..b, ∫ θ in 0..2 * π, f (s + θ * Complex.I) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : e ⁻¹' box a b = Icc a b ×ˢ Icc 0 (2 * π) := by
    ext p
    rw [mem_preimage, mem_box]
    rfl
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ f (e p)) (Icc a b ×ˢ Icc 0 (2 * π)) := by
    rw [← hpre]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hf
  have h2 : ∫ P in box a b, f P = ∫ p in Icc a b ×ˢ Icc 0 (2 * π), f (e p) := by
    rw [← hpre]
    exact (he.setIntegral_preimage_emb e.measurableEmbedding f (box a b)).symm
  have he' (s θ : ℝ) : e (s, θ) = s + θ * Complex.I := by
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd_symm_apply]
  have h3 : Integrable (fun p : ℝ × ℝ ↦ f (e p))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc 0 (2 * π)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h1
  have h4 (s : ℝ) : ∫ θ in Icc 0 (2 * π), f (e (s, θ)) =
      ∫ θ in 0..2 * π, f (s + θ * Complex.I) := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h2π]
    simp only [he']
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact h3.integral_prod_left.congr (Eventually.of_forall h4)
  · rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ h3,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (Eventually.of_forall h4)

-- Integrals over boxes in the exponential coordinate are integrals of circle averages.
theorem setIntegral_box_expPull {φ : ℂ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hφ : IntegrableOn (expPull φ r) (box a b)) :
    IntervalIntegrable (fun s ↦ circleAverage φ 0 (r * exp s)) volume a b ∧
      ∫ P in box a b, expPull φ r P = 2 * π * ∫ s in a..b, circleAverage φ 0 (r * exp s) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨h1, h2⟩ := setIntegral_box hab hφ
  have h3 (s : ℝ) : ∫ θ in 0..2 * π, expPull φ r (s + θ * Complex.I) =
      2 * π * circleAverage φ 0 (r * exp s) := by
    rw [circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [expPull, circleMap, zero_add, Complex.exp_add]
    push_cast
    rw [mul_assoc]
  simp only [h3] at h1 h2
  refine ⟨?_, by rw [h2, intervalIntegral.integral_const_mul]⟩
  have h4 := h1.const_mul (2 * π)⁻¹
  refine h4.congr fun s _ ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ h2π.ne', one_mul]

-- Integrals of non-negative `2πi`-periodic functions over sets meeting finitely many strips are
-- bounded by integrals over boxes.
theorem setIntegral_le_of_periodic {f : ℂ → ℝ} {K : Set ℂ} (hK : MeasurableSet K) {J : Finset ℤ}
    {a b : ℝ} (hKJ : ∀ P ∈ K, P.re ∈ Icc a b ∧ stripIndex P ∈ J) (hf0 : ∀ P, 0 ≤ f P)
    (hper : ∀ (P : ℂ) (n : ℤ), f (P + n * (2 * π * Complex.I)) = f P)
    (hf : IntegrableOn f (box a b)) : ∫ P in K, f P ≤ J.card * ∫ P in box a b, f P := by
  have hbm := measurableSet_box a b
  have hF : Integrable ((box a b).indicator f) := hf.integrable_indicator hbm
  let c : ℤ → ℂ := fun j ↦ j * (2 * π * Complex.I)
  have hle : ∀ P, K.indicator f P ≤ ∑ j ∈ J, (box a b).indicator f (P - c j) := by
    intro P
    have hnn : ∀ j ∈ J, 0 ≤ (box a b).indicator f (P - c j) :=
      fun j _ ↦ indicator_nonneg (fun z _ ↦ hf0 z) _
    by_cases hP : P ∈ K
    · rw [indicator_of_mem hP]
      have h1 : P - c (stripIndex P) ∈ box a b := by
        rw [mem_box]
        have h2 : (P - c (stripIndex P)).re = P.re := by simp [c]
        have h3 : (P - c (stripIndex P)).im = P.im - stripIndex P * (2 * π) := by simp [c]
        rw [h2, h3]
        exact ⟨(hKJ P hP).1, Ico_subset_Icc_self (im_sub_stripIndex_mem P)⟩
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (hKJ P hP).2)
      rw [indicator_of_mem h1]
      have h2 := hper (P - c (stripIndex P)) (stripIndex P)
      rw [← h2]
      congr 1
      simp only [c]
      ring
    · rw [indicator_of_notMem hP]
      exact Finset.sum_nonneg hnn
  have hi (j : ℤ) : Integrable fun P ↦ (box a b).indicator f (P - c j) := hF.comp_sub_right _
  have h1 := integral_mono_of_nonneg (μ := volume)
    (Eventually.of_forall fun P ↦ indicator_nonneg (fun z _ ↦ hf0 z) P)
    (integrable_finsetSum _ fun j _ ↦ hi j) (Eventually.of_forall hle)
  rw [integral_indicator hK, integral_finsetSum _ fun j _ ↦ hi j] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 (j : ℤ) : ∫ P, (box a b).indicator f (P - c j) = ∫ P in box a b, f P := by
    rw [integral_sub_right_eq_self (fun P ↦ (box a b).indicator f P), integral_indicator hbm]
  simp only [h2, Finset.sum_const, nsmul_eq_mul]

-- Integrals of non-negative `2πi`-periodic functions over discs are bounded by integrals over
-- boxes.
theorem setIntegral_closedBall_le_of_periodic {f : ℂ → ℝ} {R : ℝ} (hf0 : ∀ P, 0 ≤ f P)
    (hper : ∀ (P : ℂ) (n : ℤ), f (P + n * (2 * π * Complex.I)) = f P)
    (hf : IntegrableOn f (box (-R) R)) :
    ∫ P in closedBall (0 : ℂ) R, f P ≤ stripCount R * ∫ P in box (-R) R, f P := by
  refine setIntegral_le_of_periodic measurableSet_closedBall (fun P hP ↦ ?_) hf0 hper hf
  have hPR : ‖P‖ ≤ R := by simpa using hP
  exact ⟨abs_le.1 ((Complex.abs_re_le_norm P).trans hPR), stripIndex_mem hPR⟩

end ValueDistribution

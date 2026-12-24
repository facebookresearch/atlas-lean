/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.PointwiseHolderImages
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.Jacobian

open Set Filter Metric MeasureTheory MeasureTheory.Measure PointwiseHolderImages
open scoped ENNReal NNReal Topology MeasureTheory

-- Jiří Lebl, Basic Analysis II, v6.3, §10.3, Exercise 10.3.6(b), p. 115, https://www.jirka.org/ra/.
-- Differentiability along the null set itself suffices, by the point-centered Big-O bound.
example {n : ℕ} {U A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : ContDiffOn ℝ 1 f U) (hsub : A ⊆ U) (hA : volume A = 0) : volume (f '' A) = 0 := by
  apply volume_image_null hA; intro x hx
  have hd := ((h.differentiableOn one_ne_zero).mono hsub x hx).hasFDerivWithinAt
  obtain ⟨c, hc, H⟩ := hd.isBigO_sub.exists_pos
  refine ⟨⟨c, hc.le⟩, ?_⟩
  filter_upwards [H.bound] with y hy
  change dist (f x) (f y) ≤ c * dist x y
  rw [dist_comm (f x), dist_comm x, dist_eq_norm, dist_eq_norm]; exact hy

-- Dilation on an interval attains the constant in the quantitative inequality.
example : μH[1] ((fun x : ℝ => 2 * x) '' Icc 0 1) = 2 * μH[1] (Icc (0 : ℝ) 1) := by
  have he : (fun x : ℝ => 2 * x) '' Icc 0 1 = Icc 0 2 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro hy; exact ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
  rw [he, hausdorffMeasure_real, Real.volume_Icc, Real.volume_Icc]; norm_num

-- On two tangent parabolas, return the first coordinate on the upper branch and its negative
-- on the lower branch. Distances from each fixed center are controlled with constant one.
private abbrev branches : Set (ℝ × ℝ) := {p | p.2 = p.1 ^ 2 ∨ p.2 = -(p.1 ^ 2)}
private noncomputable def branchValue (p : ℝ × ℝ) : ℝ := if 0 ≤ p.2 then p.1 else -p.1

private theorem centered (p : ℝ × ℝ) (hp : p ∈ branches) :
    ∀ᶠ q in 𝓝[branches] p, dist (branchValue p) (branchValue q) ≤ dist p q := by
  rcases lt_trichotomy p.2 0 with h | h | h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (continuous_snd.continuousAt.eventually_lt continuousAt_const h)] with q hq
    simp only [branchValue, ite_eq_right h.not_ge, ite_eq_right hq.not_ge, dist_neg_neg]
    exact le_max_left ..
  · have hz : p.1 = 0 := by rcases hp with hp | hp <;> nlinarith
    apply Eventually.of_forall; intro q
    have hd : dist p.1 q.1 ≤ dist p q := le_max_left ..
    dsimp only [branchValue]; split_ifs <;> simp_all [dist_eq_norm]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt continuous_snd.continuousAt h)] with q hq
    simp only [branchValue, ite_eq_left h.le, ite_eq_left hq.le]; exact le_max_left ..

example : μH[1] (branchValue '' branches) ≤ μH[1] branches := by
  have H := measure_bound (f := branchValue) (s := branches) (r := 1) (C := 1) (d := 1)
    zero_lt_one zero_le_one (by simpa using centered)
  simpa using H

-- Yet no neighborhood of the origin in those branches has a two-point Lipschitz bound.
example (δ : ℝ) (hδ : 0 < δ) (C : ℝ≥0) :
    ¬ LipschitzOnWith C branchValue (branches ∩ ball (0 : ℝ × ℝ) δ) := by
  intro hl
  let t := min (min (δ / 2) (1 / 2)) (1 / (2 * ((C : ℝ) + 1)))
  have ht : 0 < t := lt_min (lt_min (half_pos hδ) (by norm_num)) (by positivity)
  have htδ : t ≤ δ / 2 := (min_le_left ..).trans (min_le_left ..)
  have ht1 : t ≤ 1 / 2 := (min_le_left ..).trans (min_le_right ..)
  have hc : t ≤ 1 / (2 * ((C : ℝ) + 1)) := min_le_right ..
  have hc' := (le_div_iff₀ (by positivity : 0 < 2 * ((C : ℝ) + 1))).mp hc
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left ht1 ht.le]
  have hplus : (t, t ^ 2) ∈ branches ∩ ball (0 : ℝ × ℝ) δ := by
    refine ⟨Or.inl rfl, ?_⟩; simp [mem_ball, abs_of_pos ht]; grind
  have hminus : (t, -(t ^ 2)) ∈ branches ∩ ball (0 : ℝ × ℝ) δ := by
    refine ⟨Or.inr rfl, ?_⟩; simp [mem_ball, abs_of_pos ht]; grind
  have H := hl.dist_le_mul _ hplus _ hminus
  simp [branchValue, Prod.dist_eq, Real.dist_eq, sq_nonneg t, ht.ne',
    abs_of_nonneg (show 0 ≤ t + t by positivity),
    abs_of_nonneg (show 0 ≤ t ^ 2 + t ^ 2 by positivity)] at H
  nlinarith [mul_le_mul_of_nonneg_right hc' ht.le]

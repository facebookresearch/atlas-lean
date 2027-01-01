/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CategoricalProjection
public import MathlibExt.Probability.CramerDistance
import Mathlib.Tactic

/-!
# The categorical projection and the Cramér distance

The categorical projection $\Pi_{\mathcal{C}}$ moves a Borel probability measure on $\mathbb{R}$
onto a fixed grid $z_1 < \dots < z_K$, sharing the mass at each point between the two nearest grid
points (`categoricalProj`). How does it act on the Cramér distance $\ell_2$, the $L^2$ distance
between distribution functions? It never increases the distance between two laws, and for a law
carried by $[z_1, z_K]$ it is the only closest law on the grid, by a Pythagorean identity.

* `cramerDistance_categoricalProj_le`:
  $\ell_2(\Pi_{\mathcal{C}} \nu_1, \Pi_{\mathcal{C}} \nu_2) \le \ell_2(\nu_1, \nu_2)$ in
  $[0, \infty]$ for all laws $\nu_1, \nu_2$.
* `cramerDistance_lt_top`, `measure_compl_Icc_eq_zero_of_mem`: two laws carried by $[a, b]$ are at
  finite Cramér distance, and a law on the grid is carried by $[a, b]$.
* `cramerDistance_sq_eq_add`: for $\mu$ carried by $[z_1, z_K]$ and $\nu$ on the grid,
  $\ell_2^2(\mu, \nu)$ is
  $\ell_2^2(\mu, \Pi_{\mathcal{C}} \mu) + \ell_2^2(\Pi_{\mathcal{C}} \mu, \nu)$.
* `cramerDistance_categoricalProj_le_of_mem`: hence
  $\ell_2(\mu, \Pi_{\mathcal{C}} \mu) \le \ell_2(\mu, \nu)$, with equality only for
  $\nu = \Pi_{\mathcal{C}} \mu$.
* `cramerDistance_sq_eq_sum_of_mem`: for two laws on the grid,
  $\ell_2^2(\nu, \nu') = \sum_i (z_{i+1} - z_i) (F_\nu(z_i) - F_{\nu'}(z_i))^2$.

**Reading.** Projecting two laws onto a grid can only bring them closer in the Cramér distance; and
among the laws on the grid, the projection of a law carried by $[z_1, z_K]$ is the closest to it.

## Implementation notes

The grid is a partition `P : Partition a b` of $[a, b]$ with the points `P.points i`, as in
`categoricalProj`. On each cell $[z_i, z_{i+1})$ the distribution function of a projection is the
average of the original distribution function over the cell (`cdf_categoricalProj_of_mem_Ico`), and
that of a law on the grid is constant; both statements reduce to integrals over the cells.

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.CategoricalProjection

open MathlibExt.Analysis.Integration MathlibExt.Probability.CramerDistance

variable {a b : ℝ} (P : Partition a b)

-- A distribution function is integrable on every bounded interval.
private lemma intervalIntegrable_cdf (ν : ProbabilityMeasure ℝ) (u v : ℝ) :
    IntervalIntegrable (fun t ↦ cdf (ν : Measure ℝ) t) volume u v :=
  (cdf (ν : Measure ℝ)).mono.intervalIntegrable

-- So is the squared difference of two distribution functions.
private lemma intervalIntegrable_cdf_sub_sq (ν₁ ν₂ : ProbabilityMeasure ℝ) (u v : ℝ) :
    IntervalIntegrable (fun t ↦ (cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t) ^ 2) volume
      u v := by
  refine (intervalIntegrable_iff).2 (Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_)
  · exact measure_Ioc_lt_top.ne |>.lt_top.ne
  · exact (aestronglyMeasurable_cdf_sub ν₁ ν₂).pow 2
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
    have := abs_cdf_sub_le ν₁ ν₂ t
    nlinarith [abs_nonneg (cdf (ν₁ : Measure ℝ) t - cdf (ν₂ : Measure ℝ) t)]

-- The integral over `[a, b]` is the sum of the integrals over the cells of the grid.
private lemma intervalIntegral_eq_sum_cells {g : ℝ → ℝ}
    (hg : ∀ u v, IntervalIntegrable g volume u v) :
    ∫ t in a..b, g t = ∑ j : Fin P.n, ∫ t in P.points j.castSucc..P.points j.succ, g t := by
  set z : ℕ → ℝ := fun k ↦ P.points ⟨min k P.n, by omega⟩ with hz
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := z)
    (n := P.n) fun k _ ↦ hg _ _
  have h0 : z 0 = a := by simp only [hz, ← P.first]; rfl
  have hn : z P.n = b := by simp only [hz, ← P.last, min_self]; rfl
  rw [h0, hn] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in z k..z (k + 1), g x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : z j = P.points j.castSucc := by
    simp only [hz]; congr 1; ext; simp
  have h2 : z (j + 1) = P.points j.succ := by
    simp only [hz]; congr 1; ext; simp
  rw [h1, h2]

-- Subtracting the average of a function over an interval leaves integral zero.
private lemma integral_sub_avg {u v : ℝ} (huv : u < v) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume u v) :
    ∫ t in u..v, (g t - (v - u)⁻¹ * ∫ s in u..v, g s) = 0 := by
  rw [intervalIntegral.integral_sub hg intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp [(sub_pos.2 huv).ne']
  ring

-- The square of the average, times the length, is at most the integral of the square.
private lemma mul_sq_avg_le {u v : ℝ} (huv : u < v) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume u v) (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume u v) :
    (v - u) * ((v - u)⁻¹ * ∫ s in u..v, g s) ^ 2 ≤ ∫ t in u..v, g t ^ 2 := by
  set c := (v - u)⁻¹ * ∫ s in u..v, g s with hc
  have h0 : 0 ≤ ∫ t in u..v, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg huv.le fun t _ ↦ sq_nonneg _
  have hexp : ∫ t in u..v, (g t - c) ^ 2 =
      (∫ t in u..v, g t ^ 2) - 2 * c * (∫ t in u..v, g t) + (v - u) * c ^ 2 := by
    have e : (fun t ↦ (g t - c) ^ 2) = fun t ↦ g t ^ 2 - 2 * c * g t + c ^ 2 := by
      funext t; ring
    rw [e, intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have hint : ∫ t in u..v, g t = (v - u) * c := by
    rw [hc]; field_simp [(sub_pos.2 huv).ne']
  rw [hexp, hint] at h0
  nlinarith

-- Interval integrals that agree on the open interval.
private lemma intervalIntegral_congr_Ioo {u v : ℝ} (huv : u ≤ v) {f g : ℝ → ℝ}
    (h : EqOn f g (Ioo u v)) : ∫ t in u..v, f t = ∫ t in u..v, g t := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

-- The integral of `(g - d)²` splits at the average of `g`.
private lemma integral_sub_sq_eq {u v : ℝ} (huv : u < v) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume u v) (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume u v)
    (d : ℝ) :
    ∫ t in u..v, (g t - d) ^ 2 = (∫ t in u..v, (g t - (v - u)⁻¹ * ∫ s in u..v, g s) ^ 2) +
      (v - u) * ((v - u)⁻¹ * (∫ s in u..v, g s) - d) ^ 2 := by
  set c := (v - u)⁻¹ * ∫ s in u..v, g s with hc
  have h0 := integral_sub_avg huv hg
  rw [← hc] at h0
  have hgc : IntervalIntegrable (fun t ↦ g t - c) volume u v := hg.sub intervalIntegrable_const
  have hgc2 : IntervalIntegrable (fun t ↦ (g t - c) ^ 2) volume u v := by
    have e : (fun t ↦ (g t - c) ^ 2) = fun t ↦ g t ^ 2 - 2 * c * g t + c ^ 2 := by funext t; ring
    rw [e]; exact (hg2.sub (hg.const_mul _)).add intervalIntegrable_const
  have e : (fun t ↦ (g t - d) ^ 2) =
      fun t ↦ (g t - c) ^ 2 + 2 * (c - d) * (g t - c) + (c - d) ^ 2 := by funext t; ring
  rw [e, intervalIntegral.integral_add (hgc2.add (hgc.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add hgc2 (hgc.const_mul _), intervalIntegral.integral_const_mul, h0,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

-- A function of `ℝ` that vanishes off `[a, b]` has the Lebesgue integral of its integral on
-- `[a, b]`, for a function with integrable square there.
private lemma lintegral_ofReal_eq (hab : a ≤ b) {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hf : ∀ t, t ∉ Icc a b → f t = 0) (hint : IntervalIntegrable f volume a b) :
    ∫⁻ t, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in a..b, f t) := by
  have e : (fun t ↦ ENNReal.ofReal (f t)) = (Icc a b).indicator fun t ↦ ENNReal.ofReal (f t) := by
    funext t
    by_cases ht : t ∈ Icc a b
    · simp [ht]
    · simp [ht, hf t ht]
  rw [e, lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hint
  · exact Filter.Eventually.of_forall hf0

-- The Lebesgue integral of a nonnegative function bounds its integral on `[a, b]`.
private lemma ofReal_le_lintegral (hab : a ≤ b) {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hint : IntervalIntegrable f volume a b) :
    ENNReal.ofReal (∫ t in a..b, f t) ≤ ∫⁻ t, ENNReal.ofReal (f t) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal]
  · exact setLIntegral_le_lintegral _ _
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint
  · exact Filter.Eventually.of_forall hf0

-- A law carried by `[a, b]` has distribution function `0` below `a` and `1` from `b` on.
private lemma cdf_eq_zero_of_lt {μ : ProbabilityMeasure ℝ} (hμ : (μ : Measure ℝ) (Icc a b)ᶜ = 0)
    {t : ℝ} (ht : t < a) : cdf (μ : Measure ℝ) t = 0 := by
  rw [cdf_eq_real, measureReal_def, measure_mono_null (fun x hx ↦ ?_) hμ, ENNReal.toReal_zero]
  exact fun h ↦ (lt_irrefl _ ((mem_Iic.1 hx).trans_lt ht |>.trans_le h.1))

-- The distribution function of a law carried by `[a, b]` is `1` from `b` on.
private lemma cdf_eq_one_of_le {μ : ProbabilityMeasure ℝ} (hμ : (μ : Measure ℝ) (Icc a b)ᶜ = 0)
    {t : ℝ} (ht : b ≤ t) : cdf (μ : Measure ℝ) t = 1 := by
  have h : (μ : Measure ℝ) (Iic t)ᶜ = 0 :=
    measure_mono_null (show (Iic t)ᶜ ⊆ (Icc a b)ᶜ from
      fun x hx h ↦ hx (mem_Iic.2 (h.2.trans ht))) hμ
  rw [cdf_eq_real, measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 h,
    ENNReal.toReal_one]

/-- **A law on a grid of K ≥ 1 points is carried by the grid interval.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. Every probability measure $\nu$ on
$\{z_1, \dots, z_K\}$ satisfies $\nu(\mathbb{R} \setminus [a, b]) = 0$.

Source: derived here. -/
theorem measure_compl_Icc_eq_zero_of_mem {ν : ProbabilityMeasure ℝ} (hν : ν ∈ gridMeasures P) :
    (ν : Measure ℝ) (Icc a b)ᶜ = 0 := by
  refine measure_mono_null (compl_subset_compl.2 ?_) hν
  rintro _ ⟨i, rfl⟩
  exact ⟨P.first.symm.le.trans (P.ordered.monotone (Fin.zero_le i)),
    (P.ordered.monotone (Fin.le_last i)).trans P.last.le⟩

-- A law on the grid has a distribution function constant on each cell.
private lemma cdf_eq_of_mem_gridMeasures {ν : ProbabilityMeasure ℝ} (hν : ν ∈ gridMeasures P)
    (j : Fin P.n) {t : ℝ} (ht₁ : P.points j.castSucc ≤ t) (ht₂ : t < P.points j.succ) :
    cdf (ν : Measure ℝ) t = cdf (ν : Measure ℝ) (P.points j.castSucc) := by
  have hnull : (ν : Measure ℝ) (Ioc (P.points j.castSucc) t) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hν
    rintro ⟨i, rfl⟩
    have h1 : j.castSucc < i := P.ordered.lt_iff_lt.1 hx.1
    have h2 : i < j.succ := P.ordered.lt_iff_lt.1 (hx.2.trans_lt ht₂)
    rw [Fin.lt_def, Fin.val_castSucc] at h1
    rw [Fin.lt_def, Fin.val_succ] at h2
    omega
  have hle : (ν : Measure ℝ) (Iic t) ≤ (ν : Measure ℝ) (Iic (P.points j.castSucc)) := by
    calc (ν : Measure ℝ) (Iic t)
        ≤ (ν : Measure ℝ) (Iic (P.points j.castSucc) ∪ Ioc (P.points j.castSucc) t) :=
          measure_mono (by rw [Iic_union_Ioc_eq_Iic ht₁])
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hnull, add_zero])
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    le_antisymm hle (measure_mono (Iic_subset_Iic.2 ht₁))]

/-- **The categorical projection does not expand the Cramér distance, for every grid of K ≥ 1
points.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers, with categorical
projection $\Pi_{\mathcal{C}}$ and Cramér distance $\ell_2$. For all Borel probability measures
$\nu_1, \nu_2$ on $\mathbb{R}$,
$\ell_2(\Pi_{\mathcal{C}} \nu_1, \Pi_{\mathcal{C}} \nu_2) \le \ell_2(\nu_1, \nu_2)$ in
$[0, \infty]$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem cramerDistance_categoricalProj_le (ν₁ ν₂ : ProbabilityMeasure ℝ) :
    cramerDistance (categoricalProj P ν₁) (categoricalProj P ν₂) ≤ cramerDistance ν₁ ν₂ := by
  rw [cramerDistance_eq_lintegral, cramerDistance_eq_lintegral]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hab := P.a_le_b
  rw [lintegral_ofReal_eq hab (fun _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
    (intervalIntegrable_cdf_sub_sq _ _ a b)]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_le_lintegral hab (fun _ ↦ sq_nonneg _) (intervalIntegrable_cdf_sub_sq ν₁ ν₂ a b))
    rw [intervalIntegral_eq_sum_cells P fun u v ↦ intervalIntegrable_cdf_sub_sq _ _ u v,
      intervalIntegral_eq_sum_cells P fun u v ↦ intervalIntegrable_cdf_sub_sq ν₁ ν₂ u v]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have huv : P.points j.castSucc < P.points j.succ := P.ordered (by exact Fin.castSucc_lt_succ)
    have hD := (intervalIntegrable_cdf ν₁ (P.points j.castSucc) (P.points j.succ)).sub
      (intervalIntegrable_cdf ν₂ (P.points j.castSucc) (P.points j.succ))
    rw [intervalIntegral_congr_Ioo huv.le (g := fun _ ↦ ((P.points j.succ - P.points j.castSucc)⁻¹ *
      ∫ s in P.points j.castSucc..P.points j.succ,
        (cdf (ν₁ : Measure ℝ) s - cdf (ν₂ : Measure ℝ) s)) ^ 2) fun t ht ↦ ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · exact mul_sq_avg_le huv hD (intervalIntegrable_cdf_sub_sq ν₁ ν₂ _ _)
    · simp only
      rw [cdf_categoricalProj_of_mem_Ico P ν₁ j ht.1.le ht.2,
        cdf_categoricalProj_of_mem_Ico P ν₂ j ht.1.le ht.2,
        intervalIntegral.integral_sub (intervalIntegrable_cdf ν₁ _ _)
          (intervalIntegrable_cdf ν₂ _ _)]
      ring
  · simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [cdf_categoricalProj_of_lt_left P _ ht, cdf_categoricalProj_of_lt_left P _ ht]; simp
    · rw [cdf_categoricalProj_of_right_le P _ ht.le, cdf_categoricalProj_of_right_le P _ ht.le]
      simp

-- The square of a distribution function is integrable on every bounded interval.
private lemma intervalIntegrable_cdf_sq (ν : ProbabilityMeasure ℝ) (u v : ℝ) :
    IntervalIntegrable (fun t ↦ cdf (ν : Measure ℝ) t ^ 2) volume u v :=
  Monotone.intervalIntegrable fun _ _ h ↦
    pow_le_pow_left₀ (cdf_nonneg _ _) ((cdf (ν : Measure ℝ)).mono h) 2

/-- **Pythagorean identity for the categorical projection, for a grid of K ≥ 1 points, a law carried
by the grid interval and a law on the grid.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of
$K \ge 1$ real numbers, with categorical projection $\Pi_{\mathcal{C}}$ and Cramér distance
$\ell_2$. Let $\mu$ be a Borel probability measure on $\mathbb{R}$ with
$\mu(\mathbb{R} \setminus [z_1, z_K]) = 0$ and $\nu$ a probability measure on $\{z_1, \dots, z_K\}$.
Then
$\ell_2^2(\mu, \nu) = \ell_2^2(\mu, \Pi_{\mathcal{C}} \mu) + \ell_2^2(\Pi_{\mathcal{C}} \mu, \nu)$,
where the three terms are finite, all three laws being carried by $[z_1, z_K]$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem cramerDistance_sq_eq_add {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) (Icc a b)ᶜ = 0) (hν : ν ∈ gridMeasures P) :
    cramerDistance μ ν ^ 2 =
      cramerDistance μ (categoricalProj P μ) ^ 2 + cramerDistance (categoricalProj P μ) ν ^ 2 := by
  have hab := P.a_le_b
  have hν' := measure_compl_Icc_eq_zero_of_mem P hν
  set ρ := categoricalProj P μ with hρ
  -- outside `[a, b]` the three distribution functions agree
  have hout : ∀ t, t ∉ Icc a b → cdf (μ : Measure ℝ) t = cdf (ν : Measure ℝ) t ∧
      cdf (μ : Measure ℝ) t = cdf (ρ : Measure ℝ) t := by
    intro t ht
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [cdf_eq_zero_of_lt hμ ht, cdf_eq_zero_of_lt hν' ht, hρ,
        cdf_categoricalProj_of_lt_left P _ ht]
      simp
    · rw [cdf_eq_one_of_le hμ ht.le, cdf_eq_one_of_le hν' ht.le, hρ,
        cdf_categoricalProj_of_right_le P _ ht.le]
      simp
  rw [cramerDistance_sq, cramerDistance_sq, cramerDistance_sq,
    lintegral_ofReal_eq hab (fun _ ↦ sq_nonneg _) (fun t ht ↦ by simp [(hout t ht).1])
      (intervalIntegrable_cdf_sub_sq _ _ a b),
    lintegral_ofReal_eq hab (fun _ ↦ sq_nonneg _) (fun t ht ↦ by simp [(hout t ht).2])
      (intervalIntegrable_cdf_sub_sq _ _ a b),
    lintegral_ofReal_eq hab (fun _ ↦ sq_nonneg _)
      (fun t ht ↦ by simp [← (hout t ht).2, (hout t ht).1])
      (intervalIntegrable_cdf_sub_sq _ _ a b),
    ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)]
  congr 1
  rw [intervalIntegral_eq_sum_cells P fun u v ↦ intervalIntegrable_cdf_sub_sq _ _ u v,
    intervalIntegral_eq_sum_cells P fun u v ↦ intervalIntegrable_cdf_sub_sq _ _ u v,
    intervalIntegral_eq_sum_cells P fun u v ↦ intervalIntegrable_cdf_sub_sq _ _ u v,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set u := P.points j.castSucc
  set v := P.points j.succ
  have huv : u < v := P.ordered (by exact Fin.castSucc_lt_succ)
  set c := (v - u)⁻¹ * ∫ s in u..v, cdf (μ : Measure ℝ) s with hc
  set d := cdf (ν : Measure ℝ) u
  have hρc : ∀ t ∈ Ioo u v, cdf (ρ : Measure ℝ) t = c := fun t ht ↦
    cdf_categoricalProj_of_mem_Ico P μ j ht.1.le ht.2
  have hνd : ∀ t ∈ Ioo u v, cdf (ν : Measure ℝ) t = d := fun t ht ↦
    cdf_eq_of_mem_gridMeasures P hν j ht.1.le ht.2
  have e1 : ∫ t in u..v, (cdf (μ : Measure ℝ) t - cdf (ν : Measure ℝ) t) ^ 2 =
      ∫ t in u..v, (cdf (μ : Measure ℝ) t - d) ^ 2 :=
    intervalIntegral_congr_Ioo huv.le fun t ht ↦ by simp only [hνd t ht]
  have e2 : ∫ t in u..v, (cdf (μ : Measure ℝ) t - cdf (ρ : Measure ℝ) t) ^ 2 =
      ∫ t in u..v, (cdf (μ : Measure ℝ) t - c) ^ 2 :=
    intervalIntegral_congr_Ioo huv.le fun t ht ↦ by simp only [hρc t ht]
  have e3 : ∫ t in u..v, (cdf (ρ : Measure ℝ) t - cdf (ν : Measure ℝ) t) ^ 2 =
      ∫ _ in u..v, (c - d) ^ 2 :=
    intervalIntegral_congr_Ioo huv.le fun t ht ↦ by simp only [hρc t ht, hνd t ht]
  rw [e1, e2, e3, intervalIntegral.integral_const, smul_eq_mul,
    integral_sub_sq_eq huv (intervalIntegrable_cdf μ u v) (intervalIntegrable_cdf_sq μ u v) d]

/-- **Two laws carried by an interval [a, b] are at finite Cramér distance.** For $a \le b$ and
Borel probability measures $\nu_1, \nu_2$ on $\mathbb{R}$ with
$\nu_1(\mathbb{R} \setminus [a, b]) = \nu_2(\mathbb{R} \setminus [a, b]) = 0$, the Cramér distance
$\ell_2(\nu_1, \nu_2)$ is finite.

Source: derived here. -/
theorem cramerDistance_lt_top {ν₁ ν₂ : ProbabilityMeasure ℝ} (hab : a ≤ b)
    (h₁ : (ν₁ : Measure ℝ) (Icc a b)ᶜ = 0) (h₂ : (ν₂ : Measure ℝ) (Icc a b)ᶜ = 0) :
    cramerDistance ν₁ ν₂ < ∞ := by
  have h : cramerDistance ν₁ ν₂ ^ 2 < ∞ := by
    rw [cramerDistance_sq, lintegral_ofReal_eq hab (fun _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
      (intervalIntegrable_cdf_sub_sq _ _ a b)]
    · exact ENNReal.ofReal_lt_top
    · simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · rw [cdf_eq_zero_of_lt h₁ ht, cdf_eq_zero_of_lt h₂ ht]; simp
      · rw [cdf_eq_one_of_le h₁ ht.le, cdf_eq_one_of_le h₂ ht.le]; simp
  simpa [WithTop.pow_lt_top_iff] using h

/-- **For a grid of K ≥ 1 points, the categorical projection of a law carried by the grid interval
is its only Cramér-closest law on the grid.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of
$K \ge 1$ real numbers, with categorical projection $\Pi_{\mathcal{C}}$ and Cramér distance
$\ell_2$. Let $\mu$ be a Borel probability measure on $\mathbb{R}$ with
$\mu(\mathbb{R} \setminus [z_1, z_K]) = 0$ and $\nu$ a probability measure on $\{z_1, \dots, z_K\}$.
Then $\ell_2(\mu, \Pi_{\mathcal{C}} \mu) \le \ell_2(\mu, \nu)$, with equality only when
$\nu = \Pi_{\mathcal{C}} \mu$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem cramerDistance_categoricalProj_le_of_mem {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) (Icc a b)ᶜ = 0) (hν : ν ∈ gridMeasures P) :
    cramerDistance μ (categoricalProj P μ) ≤ cramerDistance μ ν ∧
      (cramerDistance μ (categoricalProj P μ) = cramerDistance μ ν →
        ν = categoricalProj P μ) := by
  have h := cramerDistance_sq_eq_add P hμ hν
  have hfin : cramerDistance μ (categoricalProj P μ) < ∞ :=
    cramerDistance_lt_top P.a_le_b hμ
      (measure_compl_Icc_eq_zero_of_mem P (categoricalProj_mem_gridMeasures P μ))
  refine ⟨?_, ?_⟩
  · have hsq : cramerDistance μ (categoricalProj P μ) ^ 2 ≤ cramerDistance μ ν ^ 2 :=
      h ▸ le_self_add
    have := ENNReal.rpow_le_rpow hsq (z := ((2 : ℕ) : ℝ)⁻¹) (by positivity)
    rwa [ENNReal.pow_rpow_inv_natCast two_ne_zero, ENNReal.pow_rpow_inv_natCast two_ne_zero]
      at this
  intro heq
  rw [← heq] at h
  have h0 : cramerDistance (categoricalProj P μ) ν ^ 2 = 0 := by
    have hne : cramerDistance μ (categoricalProj P μ) ^ 2 ≠ ∞ :=
      (WithTop.pow_lt_top_iff.2 (Or.inl hfin)).ne
    exact (ENNReal.add_right_inj hne).1 (h.symm.trans (add_zero _).symm)
  exact (eq_of_cramerDistance_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- **For a grid of K ≥ 1 points, the squared Cramér distance between two laws on the grid is a
weighted sum over the cells.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real
numbers, with Cramér distance $\ell_2$. For probability measures $\nu, \nu'$ on
$\{z_1, \dots, z_K\}$, $\ell_2^2(\nu, \nu')$ is
$\sum_{i=1}^{K-1} (z_{i+1} - z_i) \, (F_\nu(z_i) - F_{\nu'}(z_i))^2$.

Source: derived here. -/
theorem cramerDistance_sq_eq_sum_of_mem {ν ν' : ProbabilityMeasure ℝ} (hν : ν ∈ gridMeasures P)
    (hν' : ν' ∈ gridMeasures P) :
    cramerDistance ν ν' ^ 2 = ENNReal.ofReal (∑ j : Fin P.n,
      (P.points j.succ - P.points j.castSucc) *
        (cdf (ν : Measure ℝ) (P.points j.castSucc) -
          cdf (ν' : Measure ℝ) (P.points j.castSucc)) ^ 2) := by
  have h₁ := measure_compl_Icc_eq_zero_of_mem P hν
  have h₂ := measure_compl_Icc_eq_zero_of_mem P hν'
  rw [cramerDistance_sq, lintegral_ofReal_eq P.a_le_b (fun _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
    (intervalIntegrable_cdf_sub_sq _ _ a b)]
  · rw [intervalIntegral_eq_sum_cells P fun u v ↦ intervalIntegrable_cdf_sub_sq _ _ u v]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have huv : P.points j.castSucc < P.points j.succ := P.ordered (by exact Fin.castSucc_lt_succ)
    rw [intervalIntegral_congr_Ioo huv.le (g := fun _ ↦ (cdf (ν : Measure ℝ) (P.points j.castSucc) -
      cdf (ν' : Measure ℝ) (P.points j.castSucc)) ^ 2) fun t ht ↦ by
        simp only [cdf_eq_of_mem_gridMeasures P hν j ht.1.le ht.2,
          cdf_eq_of_mem_gridMeasures P hν' j ht.1.le ht.2],
      intervalIntegral.integral_const, smul_eq_mul]
  · simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [cdf_eq_zero_of_lt h₁ ht, cdf_eq_zero_of_lt h₂ ht]; simp
    · rw [cdf_eq_one_of_le h₁ ht.le, cdf_eq_one_of_le h₂ ht.le]; simp

end MathlibExt.Probability.CategoricalProjection

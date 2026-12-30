/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous representatives along lines

If functions `G n`, continuously differentiable in the first variable, converge almost everywhere
to `w` and their derivatives in the first variable converge weakly to `g`, then on almost every
horizontal line `w` agrees almost everywhere with a primitive of `g`.
-/

public section

open Set MeasureTheory Filter Topology Function

namespace ValueDistribution

-- The integral of a jointly measurable function over an interval with a variable endpoint is
-- jointly measurable.
theorem stronglyMeasurable_intervalIntegral_prod {g : ℝ → ℝ → ℝ}
    (hg : StronglyMeasurable (uncurry g)) (x₀ : ℝ) :
    StronglyMeasurable fun p : ℝ × ℝ ↦ ∫ t in x₀..p.1, g t p.2 := by
  have h1 : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
      {q : (ℝ × ℝ) × ℝ | x₀ < q.2 ∧ q.2 ≤ q.1.1}.indicator (fun q ↦ g q.2 q.1.2) q := by
    refine StronglyMeasurable.indicator ?_ ?_
    · exact hg.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have h2 : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
      {q : (ℝ × ℝ) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ x₀}.indicator (fun q ↦ g q.2 q.1.2) q := by
    refine StronglyMeasurable.indicator ?_ ?_
    · exact hg.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    · exact (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
  have h3 := (h1.integral_prod_right' (ν := volume)).sub (h2.integral_prod_right' (ν := volume))
  convert h3 using 1
  ext p
  rw [intervalIntegral, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  rfl

-- **Continuous representatives along lines.**
theorem ae_exists_continuousOn_line {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJfin : volume J ≠ ⊤) {G G' : ℕ → ℝ → ℝ → ℝ}
    (hG : ∀ n y x, HasDerivAt (fun x ↦ G n x y) (G' n x y) x)
    (hGc : ∀ n, Continuous (uncurry (G n))) (hG'c : ∀ n, Continuous (uncurry (G' n)))
    {M : ℝ} (hM : ∀ n, ∀ x ∈ Icc a b, ∀ y ∈ J, |G n x y| ≤ M)
    {w g : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w)) (hg : StronglyMeasurable (uncurry g))
    (hgint : Integrable (uncurry g) ((volume.restrict (Icc a b)).prod (volume.restrict J)))
    (hlim : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict J,
      Tendsto (fun n ↦ G n x y) atTop (𝓝 (w x y)))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hweak : ∀ x x', a ≤ x → x ≤ x' → x' ≤ b → ∀ E, MeasurableSet E → E ⊆ J →
      Tendsto (fun n ↦ ∫ y in E, ∫ t in x..x', G' n t y) l
        (𝓝 (∫ y in E, ∫ t in x..x', g t y))) :
    ∀ᵐ y ∂volume.restrict J, ∃ c : ℝ → ℝ, ContinuousOn c (Icc a b) ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), w x y = c x) ∧
      IntervalIntegrable (fun t ↦ g t y) volume a b ∧
      ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, c x' - c x = ∫ t in x..x', g t y := by
  have : IsFiniteMeasure (volume.restrict J) := ⟨by simpa using hJfin.lt_top⟩
  have hwy (x : ℝ) : Measurable fun y ↦ w x y := hw.comp (measurable_const.prodMk measurable_id)
  -- the increments of `w` between good abscissas
  have key : ∀ x x', a ≤ x → x ≤ x' → x' ≤ b →
      (∀ᵐ y ∂volume.restrict J, Tendsto (fun n ↦ G n x y) atTop (𝓝 (w x y))) →
      (∀ᵐ y ∂volume.restrict J, Tendsto (fun n ↦ G n x' y) atTop (𝓝 (w x' y))) →
      ∀ᵐ y ∂volume.restrict J, w x' y - w x y = ∫ t in x..x', g t y := by
    intro x x' hax hxx' hx'b hx hx'
    have hbd (z : ℝ) (hz : z ∈ Icc a b)
        (hz' : ∀ᵐ y ∂volume.restrict J, Tendsto (fun n ↦ G n z y) atTop (𝓝 (w z y))) :
        ∀ᵐ y ∂volume.restrict J, ‖w z y‖ ≤ M := by
      filter_upwards [hz', ae_restrict_mem hJ] with y hy hyJ
      exact le_of_tendsto hy.norm (Eventually.of_forall fun n ↦ hM n z hz y hyJ)
    have hxI : x ∈ Icc a b := ⟨hax, hxx'.trans hx'b⟩
    have hx'I : x' ∈ Icc a b := ⟨hax.trans hxx', hx'b⟩
    have i1 : Integrable (fun y ↦ w x' y - w x y) (volume.restrict J) :=
      (Integrable.of_bound (hwy x').aestronglyMeasurable M (hbd x' hx'I hx')).sub
        (Integrable.of_bound (hwy x).aestronglyMeasurable M (hbd x hxI hx))
    have i2 : Integrable (fun y ↦ ∫ t in x..x', g t y) (volume.restrict J) := by
      have h1 : Integrable (uncurry g)
          ((volume.restrict (Ioc x x')).prod (volume.restrict J)) := by
        rw [Measure.prod_restrict] at hgint ⊢
        refine hgint.mono_measure (Measure.restrict_mono_set _ (prod_mono_left ?_))
        exact fun t ht ↦ ⟨hax.trans ht.1.le, ht.2.trans hx'b⟩
      have h2 := h1.integral_prod_right
      refine h2.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [intervalIntegral.integral_of_le hxx']
      rfl
    refine i1.ae_eq_of_forall_setIntegral_eq _ _ i2 fun E hE _ ↦ ?_
    rw [Measure.restrict_restrict hE]
    set F := E ∩ J with hF
    have hFm : MeasurableSet F := hE.inter hJ
    have hFJ : F ⊆ J := inter_subset_right
    have hres : volume.restrict F ≤ volume.restrict J := Measure.restrict_mono_set _ hFJ
    have : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_of_le _ hres
    refine tendsto_nhds_unique (l := l) (f := fun n ↦ ∫ y in F, ∫ t in x..x', G' n t y) ?_
      (hweak x x' hax hxx' hx'b F hFm hFJ)
    have h1 (n : ℕ) : ∫ y in F, ∫ t in x..x', G' n t y = ∫ y in F, (G n x' y - G n x y) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG n y t)
        (((hG'c n).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    simp only [h1]
    refine Tendsto.mono_left ?_ hl
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M + M) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ?_) ?_
    · exact (((hGc n).comp (continuous_const.prodMk continuous_id)).sub
        ((hGc n).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hFm] with y hy
      exact (norm_sub_le _ _).trans
        (add_le_add (hM n x' hx'I y (hFJ hy)) (hM n x hxI y (hFJ hy)))
    · filter_upwards [ae_mono hres hx, ae_mono hres hx'] with y h1 h2
      exact h2.sub h1
  -- a good base point
  obtain ⟨x₀, hx₀I, hx₀⟩ : ∃ x₀ ∈ Icc a b,
      ∀ᵐ y ∂volume.restrict J, Tendsto (fun n ↦ G n x₀ y) atTop (𝓝 (w x₀ y)) := by
    have h1 : (ae (volume.restrict (Icc a b))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      simpa using hab
    have h2 : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
    obtain ⟨x₀, h3, h4⟩ := (h2.and hlim).exists
    exact ⟨x₀, h3, h4⟩
  have h1 : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict J,
      w x y = w x₀ y + ∫ t in x₀..x, g t y := by
    filter_upwards [hlim, ae_restrict_mem measurableSet_Icc] with x hx hxI
    rcases le_total x₀ x with h | h
    · filter_upwards [key x₀ x hx₀I.1 h hxI.2 hx₀ hx] with y hy
      rw [← hy]
      ring
    · filter_upwards [key x x₀ hxI.1 h hx₀I.2 hx hx₀] with y hy
      rw [intervalIntegral.integral_symm, ← hy]
      ring
  have h2 : ∀ᵐ y ∂volume.restrict J, ∀ᵐ x ∂volume.restrict (Icc a b),
      w x y = w x₀ y + ∫ t in x₀..x, g t y := by
    rwa [← Measure.ae_ae_comm]
    refine measurableSet_eq_fun hw ?_
    exact (hw.comp (measurable_const.prodMk measurable_snd)).add
      (stronglyMeasurable_intervalIntegral_prod hg x₀).measurable
  filter_upwards [h2, hgint.prod_left_ae] with y hy hgy
  have hgy' : IntervalIntegrable (fun t ↦ g t y) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hgy
  have hgsub {x x' : ℝ} (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b) :
      IntervalIntegrable (fun t ↦ g t y) volume x x' :=
    hgy'.mono_set (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hx hx')
  refine ⟨fun x ↦ w x₀ y + ∫ t in x₀..x, g t y, ?_, hy, hgy', fun x hx x' hx' ↦ ?_⟩
  · refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' (b₁ := a) (b₂ := b) (a := x₀) hgy'
      (by rwa [uIcc_of_le hab.le])
    rwa [uIcc_of_le hab.le] at this
  · rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hgsub hx₀I hx') (hgsub hx₀I hx)]

end ValueDistribution

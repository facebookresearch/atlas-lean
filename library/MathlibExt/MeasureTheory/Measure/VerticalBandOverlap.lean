/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# How vertical bands around two graphs overlap

A measurable real graph has zero product measure. On a finite measure space, thickening two graphs
upward by the same width yields an overlap whose one-sided derivatives measure the strict and
non-strict sublevel sets of their vertical separation.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace VerticalBandOverlap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- **A measurable real graph is null over every subset of its domain.**
If $f$ is a measurable real function on a measure space $(X,\mu)$ and $S\subseteq X$, the
graph $\{(x,f(x)):x\in S\}$ has zero measure for $\mu$ times Lebesgue measure. No finiteness
of $\mu$ or measurability of $S$ is required.

Source: the graph of a continuously differentiable real function on an open Euclidean set is
posed as a null-set exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.3, Exercise 10.3.7, p. 115. The measurable-function formulation is derived here. -/
theorem graph_null (μ : Measure α) (hf : Measurable f) (s : Set α) :
    (μ.prod volume) (s.graphOn f) = 0 := by
  apply measure_mono_null (t := {p : α × ℝ | p.2 = f p.1})
  · exact fun p hp => (mem_graphOn.mp hp).2.symm
  rw [Measure.prod_apply (measurableSet_graph hf)]
  simp [preimage]

/-- **Volume of the intersection of two equal-width vertical bands.**
Over a measurable set $S$ in a measure space $(X,\mu)$, thicken the graphs of measurable
real functions $f,g$ upward using open intervals of width $w$. The product measure of their
intersection is $\int_S\max(w-|f-g|,0)\,d\mu$, as a nonnegative extended real integral.
An interval of nonpositive width is empty.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.7, p. 115, asks for nullity of a $C^1$ graph. The overlap formula for thickened
measurable graphs is derived here. -/
theorem band_intersection (μ : Measure α) (hf : Measurable f) (hg : Measurable g)
    {s : Set α} (hs : MeasurableSet s) (w : ℝ) :
    (μ.prod volume) (regionBetween f (fun x => f x + w) s ∩ regionBetween g (fun x => g x + w) s) =
      ∫⁻ x in s, ENNReal.ofReal (w - |f x - g x|) ∂μ := by
  have eq : regionBetween f (fun x => f x+w) s ∩ regionBetween g (fun x => g x+w) s =
      regionBetween (fun x => max (f x) (g x)) (fun x => min (f x+w) (g x+w)) s := by
    ext p; simp only [regionBetween, mem_inter_iff, mem_ofPred_eq, mem_Ioo, max_lt_iff, lt_min_iff]
    tauto
  rw [eq, volume_regionBetween_eq_lintegral' (hf.max hg) ((hf.add_const w).min (hg.add_const w)) hs]
  apply lintegral_congr; intro x; congr 1; dsimp
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, min_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h)]; ring

private abbrev kernel (d t : ℝ) : ℝ := max (t - d) 0

private theorem slope_bound (d w t : ℝ) : ‖slope (kernel d) w t‖ ≤ 1 := by
  by_cases ht : t = w
  · simp [ht]
  rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr ht))]
  exact (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans_eq (by rw [sub_sub_sub_cancel_right])

private theorem limit_right (d w : ℝ) :
    Tendsto (slope (kernel d) w) (𝓝[>] w) (𝓝 (if d ≤ w then 1 else 0)) := by
  by_cases h : d ≤ w
  · rw [ite_eq_left h]; apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hwt : w < t := ht
    simp only [slope_def_field, kernel, max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (h.trans hwt.le))]
    field_simp; ring
  · rw [ite_eq_right h]; apply tendsto_const_nhds.congr'
    filter_upwards [(gt_mem_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with t ht
    simp [slope_def_field, kernel, max_eq_right (sub_nonpos.mpr ht.le),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

private theorem limit_left (d w : ℝ) :
    Tendsto (slope (kernel d) w) (𝓝[<] w) (𝓝 (if d < w then 1 else 0)) := by
  by_cases h : d < w
  · rw [ite_eq_left h]; apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (lt_mem_nhds h).filter_mono nhdsWithin_le_nhds] with t ht hd
    have htw : t < w := ht
    simp only [slope_def_field, kernel, max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr hd.le)]
    field_simp [sub_ne_zero.mpr htw.ne]; ring
  · rw [ite_eq_right h]; apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htw : t < w := ht
    simp [slope_def_field, kernel, max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),
      max_eq_right (sub_nonpos.mpr (htw.le.trans (le_of_not_gt h)))]

local notation "bands" => (fun (k : α → ℝ) (w : ℝ) => regionBetween k (fun x => k x + w) univ)

/-- **The two slopes of overlap volume count strict and non-strict separation levels.**
For measurable $f,g$ on a finite measure space $(X,\mu)$, let $V(w)$ be the product measure
of the intersection of the open vertical bands between $f$ and $f+w$ and between $g$ and
$g+w$, over all of $X$. The right derivative at $w$ equals $\mu\{|f-g|\le w\}$ and the left
derivative equals $\mu\{|f-g|<w\}$. In particular the right derivative at zero is the measure
of the set where the graphs agree.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.7, p. 115, asks for nullity of a $C^1$ graph. The one-sided volume derivatives for
two measurable functions are derived here. -/
theorem overlap_slopes (μ : Measure α) [IsFiniteMeasure μ] (hf : Measurable f) (hg : Measurable g)
    (w : ℝ) : let V := fun t => (μ.prod volume).real (bands f t ∩ bands g t)
    HasDerivWithinAt V (μ.real {x | |f x - g x| ≤ w}) (Ioi w) w ∧
    HasDerivWithinAt V (μ.real {x | |f x - g x| < w}) (Iio w) w := by
  classical
  let d (x : α) := |f x - g x|
  have hd : Measurable d := continuous_abs.measurable.comp (hf.sub hg)
  let K (t : ℝ) (x : α) := kernel (d x) t
  have hm (t : ℝ) : Measurable (K t) := (measurable_const.sub hd).max measurable_const
  have hi (t : ℝ) : Integrable (K t) μ := integrable_of_le_of_le (hm t).aestronglyMeasurable
    (Eventually.of_forall fun _ => le_max_right ..) (Eventually.of_forall fun x =>
      max_le_max_right 0 (sub_le_self _ (abs_nonneg _))) (integrable_const 0) (integrable_const _)
  have he (t : ℝ) : (μ.prod volume).real (bands f t ∩ bands g t) = ∫ x, K t x ∂μ := by
    rw [measureReal_def, band_intersection μ hf hg MeasurableSet.univ, Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (f := K t) (Eventually.of_forall fun x => le_max_right ..)
        (hm t).aestronglyMeasurable]
    congr 1; apply lintegral_congr; intro x; simp [K, kernel, d, ENNReal.ofReal_max]
  have derivSide (S : Set ℝ) (hnot : w ∉ S) (T : Set α) (hT : MeasurableSet T)
      (hlim : ∀ x, Tendsto (slope (kernel (d x)) w) (𝓝[S] w) (𝓝 (T.indicator 1 x))) :
      HasDerivWithinAt (fun t => (μ.prod volume).real (bands f t ∩ bands g t)) (μ.real T) S w := by
    rw [hasDerivWithinAt_iff_tendsto_slope' hnot, ← integral_indicator_one hT]
    have H := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[S] w)
      (F := fun t x => slope (kernel (d x)) w t) (bound := fun _ => (1 : ℝ))
      (Eventually.of_forall fun t => (show Measurable (fun x => slope (kernel (d x)) w t) by
        simp only [slope_def_field]; exact ((hm t).sub (hm w)).div_const _).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => slope_bound (d x) w t)
      (integrable_const 1) (Eventually.of_forall hlim)
    refine H.congr fun t => ?_
    simp only [slope_def_field]
    rw [integral_div, integral_sub (hi t) (hi w), he, he]
  constructor
  · apply derivSide _ self_notMem_Ioi _ (measurableSet_le hd measurable_const); intro x
    simpa only [indicator_apply, Pi.one_apply, mem_ofPred_eq, d] using limit_right (d x) w
  · apply derivSide _ self_notMem_Iio _ (measurableSet_lt hd measurable_const); intro x
    simpa only [indicator_apply, Pi.one_apply, mem_ofPred_eq, d] using limit_left (d x) w

/-- **Overlap volume is differentiable precisely at separation levels of measure zero.**
For measurable real functions $f,g$ on a finite measure space $(X,\mu)$, let $V(w)$ be the
product measure of the intersection of the open bands from $f$ to $f+w$ and from $g$ to $g+w$.
Then $V$ is differentiable at $w$ exactly when $\mu\{x:|f(x)-g(x)|=w\}=0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.7, p. 115, poses the graph-nullity problem. The differentiability criterion for common
band volume is derived here. -/
theorem differentiable_iff (μ : Measure α) [IsFiniteMeasure μ] (hf : Measurable f)
    (hg : Measurable g) (w : ℝ) :
    DifferentiableAt ℝ (fun t => (μ.prod volume).real (bands f t ∩ bands g t)) w ↔
      μ {x | |f x - g x| = w} = 0 := by
  let d (x : α) := |f x - g x|
  have hd : Measurable d := continuous_abs.measurable.comp (hf.sub hg)
  have part : {x | d x ≤ w} = {x | d x < w} ∪ {x | d x = w} := by
    ext x; change d x ≤ w ↔ d x < w ∨ d x = w; exact le_iff_lt_or_eq
  have disj : Disjoint {x | d x < w} {x | d x = w} :=
    disjoint_left.mpr fun _ hlt he => (ne_of_lt hlt) he
  have mass := measureReal_union (μ := μ) disj (measurableSet_eq_fun hd measurable_const)
  rw [← part] at mass
  obtain ⟨hr, hl⟩ := overlap_slopes μ hf hg w
  constructor
  · intro h
    have h₁ := hr.derivWithin (uniqueDiffWithinAt_Ioi w)
    have h₂ := hl.derivWithin (uniqueDiffWithinAt_Iio w)
    rw [h.derivWithin (uniqueDiffWithinAt_Ioi w)] at h₁
    rw [h.derivWithin (uniqueDiffWithinAt_Iio w)] at h₂
    apply (measureReal_eq_zero_iff ..).mp
    change μ.real {x | d x = w} = 0
    linarith [show μ.real {x | d x ≤ w} = μ.real {x | d x < w} from h₁.symm.trans h₂]
  · intro h
    have eq : μ.real {x | d x ≤ w} = μ.real {x | d x < w} := by
      rw [mass, (measureReal_eq_zero_iff ..).mpr h, add_zero]
    rw [show μ.real {x | |f x - g x| ≤ w} = _ from eq] at hr
    have H := (hasDerivWithinAt_Iio_iff_Iic.mp hl).union (hasDerivWithinAt_Ioi_iff_Ici.mp hr)
    rw [Iic_union_Ici] at H
    exact (H.hasDerivAt univ_mem).differentiableAt

end VerticalBandOverlap

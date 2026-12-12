/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Tactic.NormNum

/-! # Jumps of a monotone integrand are corners of its primitive -/

public section

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology

namespace RealAnalysis

/-- **One-sided slopes of a monotone function's primitive.** If $f$ is nondecreasing on the real
line and $F(y)=\int_a^y f(t)\,dt$, the left and right derivatives of $F$ at every real $x$
are the respective left and right limits of $f$ there.

Source: derived here in connection with Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.12(a), p. 206. The exercise asks for nondifferentiability at an
interior discontinuity, not for these two evaluations. -/
theorem primitive_oneSidedDerivs {f : ℝ → ℝ} (hf : Monotone f) (a x : ℝ) :
    HasDerivWithinAt (fun y => ∫ t in a..y, f t) (leftLim f x) (Iic x) x ∧
    HasDerivWithinAt (fun y => ∫ t in a..y, f t) (rightLim f x) (Ici x) x := by
  have hmeas := hf.measurable.aestronglyMeasurable (μ := volume)
  refine ⟨integral_hasDerivWithinAt_of_tendsto_ae_right (t := Iic x) hf.intervalIntegrable
    hmeas.stronglyMeasurableAtFilter ((hf.tendsto_leftLim x).mono_left ?_),
    integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi x) hf.intervalIntegrable
      hmeas.stronglyMeasurableAtFilter ((hf.tendsto_rightLim x).mono_left inf_le_left)⟩
  -- In the left-hand FTC the closed half-line can be punctured almost everywhere.
  refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (le_principal_iff.mpr ?_)
  filter_upwards [mem_inf_of_left (self_mem_nhdsWithin : Iic x ∈ 𝓝[≤] x),
    mem_inf_of_right (volume.ae_ne x)] with y hy hne
  exact lt_of_le_of_ne hy hne

private theorem primitive_diff_iff {f : ℝ → ℝ} (hf : Monotone f) (a x : ℝ) :
    DifferentiableAt ℝ (fun y => ∫ t in a..y, f t) x ↔ ContinuousAt f x := by
  obtain ⟨hL, hR⟩ := primitive_oneSidedDerivs hf a x
  rw [hf.continuousAt_iff_leftLim_eq_rightLim]
  constructor
  · intro hd
    have H := hd.hasDerivAt
    exact ((hL.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (H.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x))).trans
      ((H.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
        (hR.derivWithin (uniqueDiffWithinAt_Ici x)))
  · intro heq
    rw [heq] at hL
    have h := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    exact h.differentiableAt

/-- **A monotone integrand is continuous precisely where its primitive is differentiable.**
Let $f$ be nondecreasing on a closed real interval $[a,b]$ and let $a<x<b$. At $x$ the
function $y\mapsto\int_a^y f(t)\,dt$ is differentiable if and only if $f$ is continuous.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.12(a), p. 206, for failure of differentiability at an interior
discontinuity. The converse uses the fundamental theorem of calculus. -/
theorem differentiableAt_primitive_iff_continuousAt {f : ℝ → ℝ} {a b x : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    DifferentiableAt ℝ (fun y => ∫ t in a..y, f t) x ↔ ContinuousAt f x := by
  have hab := hx.1.le.trans hx.2.le
  let g := IccExtend hab ((Icc a b).domRestrict f)
  have hg : Monotone g := Monotone.IccExtend hab (fun u v huv => hf u.property v.property huv)
  have heq {y : ℝ} (hy : y ∈ Icc a b) : g y = f y := IccExtend_of_mem hab _ hy
  have he : g =ᶠ[𝓝 x] f := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using heq hy
  have hp : (fun y => ∫ t in a..y, g t) =ᶠ[𝓝 x] (fun y => ∫ t in a..y, f t) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact integral_congr fun t ht => heq (uIcc_subset_Icc (left_mem_Icc.mpr hab) hy ht)
  rw [← hp.differentiableAt_iff, primitive_diff_iff hg]
  exact ⟨fun h => h.congr_of_eventuallyEq he.symm, fun h => h.congr_of_eventuallyEq he⟩

/-- **A continuous primitive with a prescribed countable set of corners.** For every countable
set $S$ of real numbers there is a nondecreasing real function $f$ with values in $[0,1]$
such that its primitive $F(x)=\int_0^x f(t)\,dt$ is continuous on the line and has a
derivative at $x$ exactly when $x\notin S$.

Source: derived here from the interior jump principle in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3, Exercise 5.3.12(a,b), p. 206.
This exact-set theorem concerns two-sided derivatives on the line; it does not assert failure
of inward derivatives at the endpoints of a closed interval. -/
theorem exists_monotone_primitive_with_corners {s : Set ℝ} (hs : s.Countable) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      Continuous (fun y => ∫ t in (0 : ℝ)..y, f t) ∧
      ∀ x, DifferentiableAt ℝ (fun y => ∫ t in (0 : ℝ)..y, f t) x ↔ x ∉ s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, monotone_const, by simp, by simp [continuous_const], ?_⟩
    simp
  obtain ⟨v, rfl⟩ := hs.exists_eq_range hne
  let p : unitInterval := ⟨1 / 2, by norm_num [mem_Icc]⟩
  have hp0 : p ≠ 0 := by intro H; have := congrArg Subtype.val H; norm_num [p] at this
  have hp1 : p ≠ 1 := by intro H; have := congrArg Subtype.val H; norm_num [p] at this
  let μ := (ProbabilityTheory.geometricMeasure p).map v
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_from_nat (f := v)).aemeasurable).mpr inferInstance
  let f := ProbabilityTheory.cdf μ
  refine ⟨f, f.mono, fun x => ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩,
    continuous_primitive (fun _ _ => f.mono.intervalIntegrable) 0, fun x => ?_⟩
  rw [primitive_diff_iff f.mono,
    MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero μ x,
    show μ {x} = ProbabilityTheory.geometricMeasure p (v ⁻¹' {x}) from
    Measure.map_apply measurable_from_nat (measurableSet_singleton x)]
  constructor
  · rintro hmass ⟨n, rfl⟩
    have hsub : ({n} : Set ℕ) ⊆ v ⁻¹' {v n} := singleton_subset_iff.mpr rfl
    have hle := measure_mono (μ := ProbabilityTheory.geometricMeasure p) hsub
    rw [hmass, ProbabilityTheory.geometricMeasure_singleton hp0] at hle
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr
      (ProbabilityTheory.geometricMeasure_pos hp0 hp1 n))) hle
  · intro hx
    have hpre : v ⁻¹' ({x} : Set ℝ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun n hn => hx ⟨n, hn⟩
    simp [hpre]

-- Squaring a differentiable function that vanishes at an endpoint would give a zero inward
-- derivative there. The square of this correction is x(1-x), with slopes 1 and -1 instead.
private lemma endpoint_sqrt_not_diff {x : ℝ} (hx : x = 0 ∨ x = 1) :
    ¬ DifferentiableWithinAt ℝ (fun t : ℝ => Real.sqrt (t * (1 - t))) (Icc 0 1) x := by
  intro hd
  have hxmem : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num [mem_Icc]
  have hz : Real.sqrt (x * (1 - x)) = 0 := by rcases hx with rfl | rfl <;> norm_num
  have hsq := hd.hasDerivWithinAt.pow 2
  have hp : HasDerivWithinAt (fun t : ℝ => t * (1 - t)) 0 (Icc 0 1) x := by
    apply (show HasDerivWithinAt ((fun t : ℝ => Real.sqrt (t * (1 - t))) ^ 2) 0 (Icc 0 1) x by
      simpa only [hz, Nat.reduceSub, pow_one, mul_zero, zero_mul] using hsq).congr_of_mem _ hxmem
    exact fun t ht => (Real.sq_sqrt (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))).symm
  have hcalc := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).hasDerivWithinAt
    (s := Icc 0 1)
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) x hxmem
  have he : (0 : ℝ) = 1 * (1 - x) + x * -1 := (hp.derivWithin hu).symm.trans (hcalc.derivWithin hu)
  rcases hx with rfl | rfl <;> norm_num at he

/-- **A continuous function without relative derivatives at the rationals of the unit interval.**
There is a real function continuous on $[0,1]$ that is not differentiable within $[0,1]$
at any rational point of this interval, including from the right at $0$ and from the left at $1$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.12(b), p. 206, with interval derivatives as in Definition 4.1.1,
p. 155. The endpoint correction is constructed here. -/
theorem exists_continuousOn_not_differentiableWithinAt_rationals :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ ∀ q : ℚ, (q : ℝ) ∈ Icc 0 1 →
      ¬ DifferentiableWithinAt ℝ F (Icc 0 1) q := by
  obtain ⟨f, hm, _, hc, hdiff⟩ := exists_monotone_primitive_with_corners
    (countable_range ((↑) : ℚ → ℝ))
  let P := fun y : ℝ => ∫ t in (0 : ℝ)..y, f t
  let B := fun y : ℝ => Real.sqrt (y * (1 - y))
  have hB : Continuous B := Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub
    continuous_id))
  refine ⟨P + B, hc.continuousOn.add hB.continuousOn, fun q hq h => ?_⟩
  by_cases he : (q : ℝ) = 0 ∨ (q : ℝ) = 1
  · have hP : DifferentiableWithinAt ℝ P (Icc 0 1) q := by
      rcases he with h0 | h1
      · rw [h0]
        exact ((primitive_oneSidedDerivs hm 0 0).2.mono Icc_subset_Ici_self).differentiableWithinAt
      · rw [h1]
        exact ((primitive_oneSidedDerivs hm 0 1).1.mono Icc_subset_Iic_self).differentiableWithinAt
    exact endpoint_sqrt_not_diff he (by simpa only [add_sub_cancel_left] using h.sub hP)
  · have h0 : 0 < (q : ℝ) := lt_of_le_of_ne hq.1 (fun e => he (Or.inl e.symm))
    have h1 : (q : ℝ) < 1 := lt_of_le_of_ne hq.2 (fun e => he (Or.inr e))
    have hdB : DifferentiableAt ℝ B q :=
      (differentiableAt_id.mul (differentiableAt_id.const_sub 1)).sqrt
        (mul_pos h0 (sub_pos.mpr h1)).ne'
    have hP : DifferentiableAt ℝ P q := by
      simpa only [add_sub_cancel_right] using (h.hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds h0 h1)).differentiableAt.sub hdB
    exact ((hdiff q).mp hP) ⟨q, rfl⟩

end RealAnalysis

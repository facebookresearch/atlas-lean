/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.NormNum

/-!
# Endpoint limits for Sobolev functions on a real interval

For each real coordinate of a lower derivative we integrate its derivative locally and
its square's derivative globally. The latter gives both a bound and limits at infinity.
-/

open Filter MeasureTheory Set Topology

namespace SobolevInterval

/-- Let `I` be an interval in `ℝ` (an order-connected set), possibly unbounded on either
side, open, closed or half-open, and possibly empty or a single point (then the statement is
vacuous or trivial).
Write a complex `Hᵐ(I)` function and its successive derivatives as `v 0, …, v m`, with
`1 ≤ m`. They are square integrable on `I`; below order `m` we use representatives
absolutely continuous on each compact subinterval, with derivative a.e. equal to the
next member. Each of these lower representatives has a finite limit from inside `I`
at every finite boundary point, and tends to zero at either infinite end present
(`I ∈ atBot` or `I ∈ atTop`). In particular `v 0` is bounded throughout `I`.

The cited setting, a nonempty open interval, is the special case `IsOpen I` and
`I.Nonempty`; neither assumption is needed here.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §2.7,
(2.117)–(2.121) and Lemma 2.31, p. 95) (not read; unverified)][teschl2014mathematical]. -/
public theorem endpoint_limits {I : Set ℝ} (hc : I.OrdConnected)
    {m : ℕ} (hm : 1 ≤ m) {v : ℕ → ℝ → ℂ}
    (hL : ∀ j ≤ m, MemLp (v j) 2 (volume.restrict I))
    (hac : ∀ j < m, ∀ x ∈ I, ∀ y ∈ I, AbsolutelyContinuousOnInterval (v j) x y)
    (hd : ∀ j < m, ∀ᵐ x ∂volume.restrict I, HasDerivAt (v j) (v (j + 1) x) x) :
    (∀ j < m, (∀ a ∈ frontier I, ∃ z : ℂ, Tendsto (v j) (𝓝[I] a) (𝓝 z)) ∧
      (I ∈ atBot → Tendsto (v j) atBot (𝓝 0)) ∧ (I ∈ atTop → Tendsto (v j) atTop (𝓝 0))) ∧
    ∃ C : ℝ, ∀ x ∈ I, ‖v 0 x‖ ≤ C := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨c, hci⟩
  · refine ⟨fun j _ => ⟨by simp, fun h => ?_, fun h => ?_⟩, 0, by simp⟩
    · exact absurd h (Filter.empty_notMem _)
    · exact absurd h (Filter.empty_notMem _)
  have hIm : MeasurableSet I := hc.measurableSet
  have coord (j : ℕ) (hj : j < m) (L : ℂ →L[ℝ] ℝ) :
      (∀ a : ℝ, ∃ z : ℝ, Tendsto (L ∘ v j) (𝓝[I] a) (𝓝 z)) ∧
      (I ∈ atBot → Tendsto (L ∘ v j) atBot (𝓝 0)) ∧
      (I ∈ atTop → Tendsto (L ∘ v j) atTop (𝓝 0)) ∧
      ∃ C : ℝ, ∀ x ∈ I, |L (v j x)| ≤ C := by
    let f := L ∘ v j
    let g := L ∘ v (j + 1)
    have hf : MemLp f 2 (volume.restrict I) := L.comp_memLp' (hL j hj.le)
    have hg : MemLp g 2 (volume.restrict I) := L.comp_memLp' (hL (j + 1) hj)
    have ha (x : ℝ) (hx : x ∈ I) : AbsolutelyContinuousOnInterval f c x :=
      L.lipschitzWith.comp_absolutelyContinuousOnInterval (hac j hj c hci x hx)
    have hd' : ∀ᵐ t, t ∈ I → deriv f t = g t := by
      filter_upwards [(ae_restrict_iff' hIm).mp (hd j hj)] with t ht htI
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht htI)).deriv
    -- Extending g by zero gives a continuous primitive on the whole line.
    constructor
    · intro a
      have hloc := ((memLp_indicator_iff_restrict hIm.nullMeasurableSet).mpr
        hg).locallyIntegrable (by norm_num)
      have hprim := intervalIntegral.continuous_primitive (f := I.indicator g) (μ := volume)
        (fun _ _ => intervalIntegrable_iff.mpr <|
          (hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc) c
      refine ⟨_, (((hprim.tendsto a).add_const (f c)).mono_left nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      change (∫ t in c..x, I.indicator g t) + f c = f x
      rw [← eq_sub_iff_add_eq, ← (ha x hx).integral_deriv_eq_sub]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd'] with t ht htx
      have htI := hc.uIcc_subset hci hx (uIoc_subset_uIcc htx)
      rw [indicator_of_mem htI, ht htI]
    -- The derivative of f² is globally integrable, even when g is only locally integrable.
    let q := I.indicator (g * f + f * g)
    have hq : Integrable q := (integrable_indicator_iff hIm).mpr
      ((hg.integrable_mul hf).add (hf.integrable_mul hg))
    have hsq (x : ℝ) (hx : x ∈ I) : (∫ t in c..x, q t) = f x ^ 2 - f c ^ 2 := by
      rw [sq, sq, ← (ha x hx).integral_deriv_mul_eq_sub (ha x hx)]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd'] with t ht htx
      have htI := hc.uIcc_subset hci hx (uIoc_subset_uIcc htx)
      simp only [q, indicator_of_mem htI, Pi.add_apply, Pi.mul_apply, ht htI]
    have decay {l : Filter ℝ} (hi : I ∈ l) (hvol : ∀ s ∈ l, volume s = ⊤) {r : ℝ}
        (hlim : Tendsto (fun x => ∫ t in c..x, q t) l (𝓝 r)) : Tendsto f l (𝓝 0) := by
      have ht : Tendsto (fun x => f x ^ 2) l (𝓝 (r + f c ^ 2)) := by
        refine (hlim.add_const _).congr' ?_
        filter_upwards [hi] with x hx using (eq_sub_iff_add_eq.mp (hsq x hx))
      have hiSq : IntegrableAtFilter (fun x => f x ^ 2) l := ⟨I, hi, hf.integrable_sq⟩
      rw [hiSq.eq_zero_of_tendsto hvol ht] at ht
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using ht.sqrt
    refine ⟨fun hi => ?_, fun hi => ?_, ?_⟩
    · refine decay hi ?_ ((intervalIntegral_tendsto_integral_Iic c hq.integrableOn
        tendsto_id).neg.congr fun x => (intervalIntegral.integral_symm x c).symm)
      intro s hs
      obtain ⟨a, ha⟩ := mem_atBot_sets.mp hs
      exact top_unique (Real.volume_Iic (a := a) ▸ measure_mono (show Iic a ⊆ s from ha))
    · refine decay hi ?_ (intervalIntegral_tendsto_integral_Ioi c hq.integrableOn tendsto_id)
      intro s hs
      obtain ⟨a, ha⟩ := mem_atTop_sets.mp hs
      exact top_unique (Real.volume_Ici (a := a) ▸ measure_mono (show Ici a ⊆ s from ha))
    · refine ⟨√((∫ t, ‖q t‖) + f c ^ 2), fun x hx => ?_⟩
      change |f x| ≤ _
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have hbound : ‖∫ t in c..x, q t‖ ≤ ∫ t, ‖q t‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
          (setIntegral_le_integral hq.norm (Eventually.of_forall fun _ => norm_nonneg _))
      rw [hsq x hx, Real.norm_eq_abs] at hbound
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans hbound)
  constructor
  · intro j hj
    obtain ⟨hr, hrb, hrt, _⟩ := coord j hj Complex.reCLM
    obtain ⟨hi, hib, hit, _⟩ := coord j hj Complex.imCLM
    have combine {l : Filter ℝ} {r s : ℝ} (h₁ : Tendsto (Complex.reCLM ∘ v j) l (𝓝 r))
        (h₂ : Tendsto (Complex.imCLM ∘ v j) l (𝓝 s)) :
        Tendsto (v j) l (𝓝 ((r : ℂ) + s * Complex.I)) := by
      simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.re_add_im] using h₁.ofReal.add (h₂.ofReal.mul_const Complex.I)
    refine ⟨fun a _ => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨r, hr'⟩ := hr a
      obtain ⟨s, hi'⟩ := hi a
      exact ⟨_, combine hr' hi'⟩
    · simpa using combine (hrb h) (hib h)
    · simpa using combine (hrt h) (hit h)
  · obtain ⟨R, hR⟩ := (coord 0 hm Complex.reCLM).2.2.2
    obtain ⟨S, hS⟩ := (coord 0 hm Complex.imCLM).2.2.2
    exact ⟨R + S, fun x hx => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (hR x hx) (hS x hx))⟩

end SobolevInterval

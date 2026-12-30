/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.Exhaustion
import Domains.Biology.CancerGenomics.DetectionDelay.KernelLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity of the mean delay

The weighted cylinder values solve the same equation on each fixed interior
rectangle from some index onward. A continuous majorant bounds them locally.
Take the classical limit, remove the weight, and pass from log levels back to
levels. At the upper side use the majorant again, this time for continuity.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {η σ : ℝ} {u m : ℝ → ℝ → ℝ}

private def ClassicalLog (f : ℝ → ℝ) (η σ : ℝ) (v : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ Iio 0) ∧
    ∃ vt vx vxx : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry vt) (Ici 0 ×ˢ Iio 0) ∧
      ContinuousOn (Function.uncurry vx) (Ici 0 ×ˢ Iio 0) ∧
      ContinuousOn (Function.uncurry vxx) (Ici 0 ×ˢ Iio 0) ∧
      ∀ t ≥ 0, ∀ x < 0, HasDerivWithinAt (fun s => v s x) (vt t x) (Ici 0) t ∧
        HasDerivAt (v t) (vx t x) x ∧ HasDerivAt (vx t) (vxx t x) x ∧
        vt t x + vx t x * logDrift f η σ t x + σ ^ 2 / 2 * vxx t x = -1

private theorem coefficients (hf : ContDiff ℝ 1 f) (η σ : ℝ) :
    ∃ V' G' : ℝ → ℝ → ℝ, Continuous (Function.uncurry V') ∧ Continuous (Function.uncurry G') ∧
      ∀ t x, HasDerivAt (potential f η σ t) (V' t x) x ∧
        HasDerivAt (weight f η σ t) (G' t x) x := by
  let V' := fun t x => -(-deriv f t * (exp (-x) * -1) / σ ^ 2) -
    σ ^ 2 / 2 * (-f t * (exp (-x) * -1) / σ ^ 2) -
    σ ^ 2 / 2 * (2 * gaugeX f η σ t x * gaugeXX f σ t x)
  let G' := fun t x => weight f η σ t x * gaugeX f η σ t x
  have hc := hf.continuous
  have hd := hf.continuous_deriv_one
  refine ⟨V', G', ?_, ?_, ?_⟩
  · simp only [Function.uncurry_def, V', gaugeX, gaugeXX, logDrift]
    fun_prop
  · simp only [Function.uncurry_def, G', weight, gauge, gaugeX, logDrift]
    fun_prop
  intro t x
  obtain ⟨_, hx, hxx⟩ := gauge_derivatives hf η σ t x
  have he := (hasDerivAt_id' x).neg.exp
  have ht := (he.const_mul (-deriv f t)).div_const (σ ^ 2)
  have h := (he.const_mul (-f t)).div_const (σ ^ 2)
  have h₂ := (hxx.pow 2).const_mul (σ ^ 2 / 2)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h₂
  exact ⟨(ht.neg.sub (h.const_mul (σ ^ 2 / 2))).sub h₂, hx.exp⟩

private theorem log_limit {n : ℕ → ℝ} (b : ∀ j, Cylinder f η σ (n j))
    (hn : Tendsto n atTop atTop) (hf : ContDiff ℝ 1 f) (hσ : 0 < σ)
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Ioc 0 1))
    (hp : ∀ t ≥ 0, ∀ x < 0, Tendsto (fun j => (b j).value t x) atTop (𝓝 (m t (exp x))) ∧
      ∀ j, 2 ≤ n j → t < n j → -n j < x → |(b j).value t x| ≤ u t (exp x) + 1) :
    ClassicalLog f η σ (fun t x => m t (exp x)) := by
  let W := fun j => (b j).w
  let w := fun t x => weight f η σ t x * m t (exp x)
  have hw (j t x) : W j t x = weight f η σ t x * (b j).value t x := by
    unfold Cylinder.value ungauge weight
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  obtain ⟨V', G', hv', hg', hd⟩ := coefficients hf η σ
  obtain ⟨hv, hg⟩ := (gauge_continuity hf η σ).2.2.2.2
  have hr (T : ℝ) (_ : 0 < T) (l r : ℝ) (_ : l < r) (hr : r < 0) :=
    (eventually_core hn T l hr).mono fun j hj =>
      (b j).field.restrict (b j).data hf hj.1 (hj.2.1.trans Ioo_subset_Icc_self) hj.2.2
  have hb (T : ℝ) (_ : 0 < T) (l r : ℝ) (_ : l < r) (hr : r < 0) :
      ∃ N ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc l r, |W j t x| ≤ N := by
    let A := fun p : ℝ × ℝ => (p.1, exp p.2)
    have ha : Continuous A := continuous_fst.prodMk (continuous_exp.comp continuous_snd)
    have hm : MapsTo A (Icc 0 T ×ˢ Icc l r) (Ici 0 ×ˢ Ioc 0 1) := fun _ h =>
      ⟨h.1.1, exp_pos _, exp_le_one_iff.mpr (h.2.2.trans hr.le)⟩
    obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hg.continuousOn.mul ((hu.comp ha.continuousOn hm).add continuousOn_const
        (g := fun _ => (1 : ℝ))))
    refine ⟨max N 0, le_max_right .., ?_⟩
    filter_upwards [eventually_core hn T l hr, hn.eventually_ge_atTop 2] with j hj hj'
    intro t ht x hx
    have hxi := hj.2.1 hx
    have hl := (hp t ht.1 x hxi.2).2 j hj' (ht.2.trans_lt hj.1) hxi.1
    have hpos : 0 ≤ weight f η σ t x := (exp_pos _).le
    rw [hw, abs_mul, abs_of_nonneg hpos]
    apply (mul_le_mul_of_nonneg_left hl hpos).trans
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (hN (t, x) ⟨ht, hx⟩).trans (le_max_left ..)
  have hl (t) (ht : 0 ≤ t) (x) (hx : x < 0) :
      Tendsto (fun j => W j t x) atTop (𝓝 (w t x)) := by
    simp_rw [hw]
    exact (hp t ht x hx).1.const_mul _
  obtain ⟨hc, wt, wx, wxx, ht, hx, hxx, hder⟩ := backward_heat_limit
    (show 0 < σ ^ 2 / 2 by positivity) hv.continuousOn hv'.continuousOn hg.continuousOn
    hg'.continuousOn (fun t _ x _ => hd t x) hr hb hl
  have he : (fun t x => m t (exp x)) = ungauge f η σ w := by
    funext t x
    unfold ungauge w weight
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [he]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ungauge_continuity hf η σ hc ht hx hxx
  refine ⟨h₀, _, _, _, h₁, h₂, h₃, fun t ht' x hx' => ?_⟩
  obtain ⟨dt, dx, dxx, eq⟩ := hder t ht' x hx'
  obtain ⟨h, h', h''⟩ := ungauge_derivatives hf η σ dt dx dxx
  exact ⟨h, h', h'', ungauge_exact hσ eq wx⟩

private theorem from_log (hv : ClassicalLog f η σ (fun t x => m t (exp x)))
    (hu : IsBackwardSolution f η σ u) (h0 : ∀ t ≥ 0, m t 1 = 0)
    (hb : ∀ t ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ m t x ∧ m t x ≤ u t x) :
    IsBackwardSolution f η σ m := by
  obtain ⟨hc, vt, vx, vxx, ht, hx, hxx, hd⟩ := hv
  let I := Ici (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  let J := Ici (0 : ℝ) ×ˢ Ioc (0 : ℝ) 1
  let A := fun p : ℝ × ℝ => (p.1, log p.2)
  have hne : ∀ p ∈ I, p.2 ≠ 0 := fun _ h => h.2.1.ne'
  have ha : ContinuousOn A I := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.log hne)
  have hm : MapsTo A I (Ici 0 ×ˢ Iio 0) := fun _ h => ⟨h.1, log_neg h.2.1 h.2.2⟩
  have hc' : ContinuousOn (Function.uncurry m) I := (hc.comp ha hm).congr fun p hp => by
    change m p.1 p.2 = m p.1 (exp (log p.2))
    rw [exp_log hp.2.1]
  let mt := fun t x => vt t (log x)
  let mx := fun t x => vx t (log x) / x
  let mxx := fun t x => (vxx t (log x) - vx t (log x)) / x ^ 2
  refine ⟨?_, h0, mt, mx, mxx, ht.comp ha hm,
    (hx.comp ha hm).div continuous_snd.continuousOn hne,
    ((hxx.comp ha hm).sub (hx.comp ha hm)).div (continuous_snd.continuousOn.pow 2)
      (fun p hp => pow_ne_zero _ (hne p hp)), ?_⟩
  · intro p hp
    rcases hp.2.2.eq_or_lt with he | he
    · have hub := (hu.1 p hp).tendsto
      have hm0 : Function.uncurry m p = 0 := by
        change m p.1 p.2 = 0
        rw [he, h0 _ hp.1]
      have hu0 : Function.uncurry u p = 0 := by
        change u p.1 p.2 = 0
        rw [he, hu.2.1 _ hp.1]
      rw [hu0] at hub
      change Tendsto (Function.uncurry m) (𝓝[J] p) (𝓝 (Function.uncurry m p))
      rw [hm0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rcases hq.2.2.eq_or_lt with e | e
        · change 0 ≤ m q.1 q.2
          rw [e, h0 _ hq.1]
        exact (hb _ hq.1 _ ⟨hq.2.1, e⟩).1
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rcases hq.2.2.eq_or_lt with e | e
        · change m q.1 q.2 ≤ u q.1 q.2
          rw [e, h0 _ hq.1, hu.2.1 _ hq.1]
        exact (hb _ hq.1 _ ⟨hq.2.1, e⟩).2
    · apply (hc' p ⟨hp.1, hp.2.1, he⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, (continuous_snd.continuousWithinAt
        (s := J) (x := p)).preimage_mem_nhdsWithin (Iio_mem_nhds he)] with q hq hq'
      exact ⟨hq.1, hq.2.1, hq'⟩
  · intro t ht' x hx'
    obtain ⟨dt, dx, dxx, eq⟩ := hd t ht' _ (log_neg hx'.1 hx'.2)
    have hn := hx'.1.ne'
    have dl := Real.hasDerivAt_log hn
    have dy := dx.comp x dl
    have dz := (dxx.comp x dl).fun_div (hasDerivAt_id' x) hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [exp_log hx'.1] at dt
      exact dt
    · rw [← div_eq_mul_inv] at dy
      apply dy.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx'.1] with y hy
      exact congrArg (m t) (exp_log hy).symm
    · rw [mul_assoc, inv_mul_cancel₀ hn, mul_one, mul_one] at dz
      exact dz
    · unfold mt mx mxx
      rw [logDrift, exp_neg, exp_log hx'.1] at eq
      rw [← eq]
      field_simp
      ring

/-- For an adapted pre-Brownian driver on a probability space with continuous paths and
increments independent of the past, a `C¹` input nonnegative on `[0,∞)`, and positive noise,
suppose `m` is the finite mean delay of the explicit started process on `[0,∞) × (0,1)`,
vanishes at one for nonnegative times, and lies below a backward solution `u` in the
interior. Then `m` is a backward solution,
including the right time derivative at zero. -/
theorem delay_regular [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hσ : 0 < σ)
    (hu : IsBackwardSolution f η σ u) (h0 : ∀ t ≥ 0, m t 1 = 0)
    (hm : ∀ t ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      let d := ∫⁻ ω, detectionDelay (started W f η σ t.toNNReal x) t.toNNReal ω ∂P
      d ≠ ⊤ ∧ m t x = d.toReal ∧ m t x ≤ u t x) : IsBackwardSolution f η σ m := by
  let n := fun j : ℕ => (j : ℝ) + 2
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ))
    (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  let b := fun j => Classical.choice
    (cylinder_nonempty hf η hσ (show 0 < n j by unfold n; positivity))
  refine from_log (log_limit b hn hf hσ hu.1 ?_) hu h0 ?_
  · intro t ht x hx
    obtain ⟨hd, he, hl⟩ := hm t ht (exp x) ⟨exp_pos _, exp_lt_one_iff.mpr hx⟩
    obtain ⟨hp, hb⟩ := cylinder_limit b hW hWc hWF hInd hf hf0 hσ hn ht hx hd
    exact ⟨he.symm ▸ hp, fun j hj ha hy => (hb j hj ha hy).trans
      (add_le_add_left (he ▸ hl) _)⟩
  · intro t ht x hx
    obtain ⟨_, he, hl⟩ := hm t ht x hx
    exact ⟨he.symm ▸ ENNReal.toReal_nonneg, hl⟩

end

end Domains.Biology.CancerGenomics.DetectionDelay

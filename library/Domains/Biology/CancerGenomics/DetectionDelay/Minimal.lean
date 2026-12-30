/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.DelayLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison with a nonnegative classical solution

In logarithmic coordinates every nonnegative solution supplies a test with constant
generator `-1` on each finite box. Discard the nonnegative terminal term and take the
increasing limit of the capped durations.
-/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {σ η x : ℝ}
variable {a T l r : ℝ} {b u g : ℝ → ℝ → ℝ}

/-- For a nonnegative box test with generator at most `-1`, its value at the initial
point bounds the expected time to exit or reach the time cap. The driven paths start
at `x ∈ (l,r)` at `0 ≤ a < T`, and the adapted pre-Brownian driver has increments
independent of the past. -/
theorem BoxTest.duration_le [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    {X : Ω → ℝ → ℝ} (hu : BoxTest a T l r σ b u g) (hX : BoxPaths F W a T σ x b X)
    (ha : 0 ≤ a) (haT : a < T) (hx : x ∈ Ioo l r)
    (hn : ∀ s ∈ Icc a T, ∀ y ∈ Icc l r, 0 ≤ u s y)
    (hg : ∀ s ∈ Icc a T, ∀ y ∈ Icc l r, g s y ≤ -1) :
    (∫⁻ ω, ENNReal.ofReal (exitAt (X ω) a T l r - a) ∂P) ≤ ENNReal.ofReal (u a x) := by
  let τ := fun ω => exitAt (X ω) a T l r
  have hc (ω) := (hX.driven ω).path
  have hτ (ω) : τ ω ∈ Icc a T := exitAt_mem haT.le _ _ _
  have hm : Measurable τ := exitAt_measurable hc hX.adapted haT.le l r
  have hi : Integrable (fun ω => τ ω - a) P := by
    refine Integrable.of_bound (hm.sub_const a).aestronglyMeasurable (T - a) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hτ ω).1)]
    linarith [(hτ ω).2]
  obtain ⟨hi', he⟩ := hu.stopped hW hWF hInd hX ha haT hx
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sub_nonneg.mpr (hτ ω).1),
    ← he]
  apply ENNReal.ofReal_le_ofReal
  refine integral_mono hi hi' (fun ω => ?_)
  have inside (s) (hs : s ∈ Icc a (τ ω)) : X ω s ∈ Icc l r :=
    through_exit (hc ω) haT (by rw [hX.start]; exact hx) hs
  have sub : Icc a (τ ω) ⊆ Icc a T := Icc_subset_Icc le_rfl (hτ ω).2
  have hgc : ContinuousOn (fun s => g s (X ω s)) (Icc a (τ ω)) :=
    hu.generator.comp (f := fun s => (s, X ω s)) (continuous_id.prodMk (hc ω)).continuousOn
      (fun s hs => ⟨sub hs, inside s hs⟩)
  have hle := intervalIntegral.integral_mono_on (μ := volume) (hτ ω).1
    (hgc.intervalIntegrable_of_Icc (hτ ω).1) (intervalIntegrable_const (c := (-1 : ℝ)))
    (fun s hs => hg s (sub hs) _ (inside s hs))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  change τ ω - a ≤ u (τ ω) (X ω (τ ω)) - ∫ s in a..τ ω, g s (X ω s)
  linarith [hn _ (hτ ω) _ (inside _ ⟨(hτ ω).1, le_rfl⟩)]

private theorem pullback_test (hu : IsBackwardSolution f η σ u) (ha : 0 ≤ a) :
    BoxTest a T l 0 σ (logDrift f η σ) (fun s y => u s (exp y)) (fun _ _ => -1) := by
  obtain ⟨hc, _, ut, ux, uxx, ht, hy, hyy, hd⟩ := hu
  let A := fun p : ℝ × ℝ => (p.1, exp p.2)
  have hA : Continuous A := continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  refine ⟨hc.comp (f := A) hA.continuousOn ?_, continuousOn_const, ?_⟩
  · exact fun p hp => ⟨ha.trans hp.1.1, exp_pos _, Real.exp_le_one_iff.mpr hp.2.2⟩
  intro S hS p q hp hpq hq
  let R := Icc a S ×ˢ Icc p q
  have hm : MapsTo A R (Ici 0 ×ˢ Ioo 0 1) := fun z hz =>
    ⟨ha.trans hz.1.1, exp_pos _, Real.exp_lt_one_iff.mpr (hz.2.2.trans_lt hq)⟩
  have hey : ContinuousOn (fun p : ℝ × ℝ => exp p.2) R :=
    (Real.continuous_exp.comp continuous_snd).continuousOn
  let y₁ := fun s y => ux s (exp y) * exp y
  let y₂ := fun s y => uxx s (exp y) * exp y * exp y + ux s (exp y) * exp y
  have G (s) (hs : s ∈ Icc a S) (y) (hy' : y ∈ Icc p q) :=
    hd s (ha.trans hs.1) (exp y) ⟨exp_pos _, Real.exp_lt_one_iff.mpr (hy'.2.trans_lt hq)⟩
  refine ⟨(fun s y => ut s (exp y)), y₁, y₂, ⟨?_, ht.comp hA.continuousOn hm,
    (hy.comp hA.continuousOn hm).mul hey, ?_, ?_⟩, ?_⟩
  · exact hc.comp (f := A) hA.continuousOn (fun z hz =>
      ⟨(hm hz).1, (hm hz).2.1, (hm hz).2.2.le⟩)
  · exact (((hyy.comp hA.continuousOn hm).mul hey).mul hey).add
      ((hy.comp hA.continuousOn hm).mul hey)
  · intro s hs y hxy
    obtain ⟨dt, dx, dxx, _⟩ := G s hs y hxy
    exact ⟨dt.mono (fun _ h => ha.trans h.1), dx.comp y (Real.hasDerivAt_exp y),
      (dxx.comp y (Real.hasDerivAt_exp y)).mul (Real.hasDerivAt_exp y)⟩
  · intro s hs y hxy
    have he := (G s hs y hxy).2.2.2
    unfold y₁ y₂ logDrift
    rw [Real.exp_neg]
    have hpos := (Real.exp_pos y).ne'
    apply Eq.trans _ he
    field_simp
    ring

/-- For continuous input nonnegative on `[0,∞)` and a positive level strictly below
one, the mean delay of the explicit started
process is bounded by every nonnegative backward solution. The driver has pre-Brownian
law and continuous adapted paths with increments independent of the past. -/
theorem started_minimal [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hf : Continuous f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hu : IsBackwardSolution f η σ u) (hn : ∀ s ≥ 0, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ u s y)
    (a : ℝ≥0) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ ω, detectionDelay (started W f η σ a x) a ω ∂P) ≤ ENNReal.ofReal (u a x) := by
  let Y := logPath W f η σ a x
  let Z (n : ℕ) (ω : Ω) := boxDuration (Y ω) a n
  have hc (ω) : Continuous (Y ω) := (logPath_driven hWc hf hf0 hx.1 η σ a a ω).path
  have hlog := Real.log_neg hx.1 hx.2
  have he (ω) : detectionDelay (started W f η σ a x) a ω = ⨆ n, Z n ω := by
    apply delay_eq_iSup (hc ω) (exp_logPath hf0 hx.1 W η σ a ω)
    rw [show Y ω a = log x from logPath_start ..]
    exact hlog
  have hm (n) : Measurable (Z n) := boxDuration_measurable hc
    (fun s _ => logPath_adapted hWc hWF hf η σ a x s) a n
  have hmono : Monotone Z := fun _ _ h ω => boxDuration_mono (hc ω) a h
  simp_rw [he]
  rw [lintegral_iSup hm hmono]
  refine iSup_le fun n => ?_
  obtain ⟨m, hnm⟩ := exists_nat_gt (max (max (a : ℝ) (-log x)) (n : ℝ))
  obtain ⟨h₀, h₁⟩ := max_lt_iff.mp hnm
  obtain ⟨hT, hl⟩ := max_lt_iff.mp h₀
  have hnm' : n ≤ m := by exact_mod_cast h₁.le
  apply (lintegral_mono (hmono hnm')).trans
  have htest := pullback_test (l := -(m : ℝ)) (T := m) hu a.coe_nonneg
  have hX := logPath_box hWc hWF hf hf0 hx.1 η σ a m
  have hnn (s : ℝ) (hs : s ∈ Icc (a : ℝ) m) (y : ℝ) (hy : y ∈ Icc (-(m : ℝ)) 0) :
      0 ≤ u s (exp y) := by
    have hpos := a.coe_nonneg.trans hs.1
    rcases hy.2.eq_or_lt with e|e
    · rw [e, exp_zero, hu.2.1 s hpos]
    · exact hn s hpos _ ⟨exp_pos _, Real.exp_lt_one_iff.mpr e⟩
  have hh := htest.duration_le hW hWF hInd hX a.coe_nonneg hT
    ⟨by linarith, hlog⟩ hnn (fun _ _ _ _ => le_rfl)
  simpa only [Real.exp_log hx.1] using! hh

end

end Domains.Biology.CancerGenomics.DetectionDelay

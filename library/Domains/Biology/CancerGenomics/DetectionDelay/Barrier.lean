/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.Minimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A start at the detection level

The defining infimum excludes the starting time itself. Use an exponential barrier for
log exits from `(-1,e)` as `e` decreases to zero. The lower endpoint and the time cap
cannot contribute to arbitrarily short exits on a continuous path starting at zero.
-/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {σ η e C k : ℝ} {a : ℝ≥0}

private def barrier (C k e y : ℝ) := C * (1 - exp (k * (y - e)))

private def driftBarrier (f : ℝ → ℝ) (η σ C k e t y : ℝ) :=
  -(C * exp (k * (y - e))) * (σ ^ 2 / 2 * k ^ 2 + logDrift f η σ t y * k)

private theorem barrier_test (hf : Continuous f) (η σ C k e a T : ℝ) :
    BoxTest a T (-1) e σ (logDrift f η σ) (fun _ => barrier C k e)
      (driftBarrier f η σ C k e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.uncurry_def, barrier]
    fun_prop
  · simp only [Function.uncurry_def, driftBarrier, logDrift]
    fun_prop
  intro S _ p q _ _ _
  let G := fun y => exp (k * (y - e))
  have hG (y) : HasDerivAt G (G y * k) y := by
    simpa only [G, mul_one] using!
      (((hasDerivAt_id' y).sub_const e).const_mul k).exp
  refine ⟨(fun _ _ => 0), (fun _ y => -(C * k) * G y),
    (fun _ y => -(C * k ^ 2) * G y), ⟨?_, continuousOn_const, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Function.uncurry_def, barrier]
    fun_prop
  · simp only [Function.uncurry_def, G]
    fun_prop
  · simp only [Function.uncurry_def, G]
    fun_prop
  · intro s _ y _
    refine ⟨(hasDerivAt_const s _).hasDerivWithinAt, ?_, ?_⟩
    · convert ((hG y).const_sub 1).const_mul C using 1 <;> first | rfl | ring
    · convert (hG y).const_mul (-(C * k)) using 1
      ring
  · intro s _ y _
    unfold G driftBarrier
    ring

private theorem barrier_bound (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (ha : 0 ≤ (a : ℝ))
    (hk : 0 < k) (he : e ∈ Ioc (0 : ℝ) 1) (hC : 0 < C)
    (heq : C * (σ ^ 2 / 2 * k ^ 2 - k * (η + σ ^ 2 / 2)) = exp (2 * k))
    (s : ℝ) (hs : (a : ℝ) ≤ s) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) e) :
    driftBarrier f η σ C k e s y ≤ -1 := by
  have hlo : -(η + σ ^ 2 / 2) ≤ logDrift f η σ s y := by
    unfold logDrift
    linarith [mul_nonneg (hf0 s (ha.trans hs)) (exp_pos (-y)).le]
  have hq : σ ^ 2 / 2 * k ^ 2 - k * (η + σ ^ 2 / 2) ≤
      σ ^ 2 / 2 * k ^ 2 + logDrift f η σ s y * k := by
    linarith [mul_le_mul_of_nonneg_right hlo hk.le]
  rw [driftBarrier, neg_mul, neg_le_neg_iff]
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [mul_right_comm C, heq, ← exp_add, ← exp_zero, Real.exp_le_exp]
  nlinarith [mul_nonneg hk.le (show 0 ≤ 2 + y - e by linarith [hy.1, he.2])]

private theorem barrier_constants (hη : 0 < η) (hσ : 0 < σ) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      C * (σ ^ 2 / 2 * k ^ 2 - k * (η + σ ^ 2 / 2)) = exp (2 * k) := by
  let D := σ ^ 2 / 2
  have hd : 0 < D := by unfold D; positivity
  let k := (η + D + 1) / D
  have hk : 0 < k := by unfold k; positivity
  have h : D * k = η + D + 1 := by unfold k; field_simp
  have he : D * k ^ 2 - k * (η + D) = k := by
    calc
      _ = k * (D * k - (η + D)) := by ring
      _ = k := by rw [h]; ring
  refine ⟨k, exp (2 * k) / k, hk, by positivity, ?_⟩
  change exp (2 * k) / k * (D * k ^ 2 - k * (η + D)) = _
  rw [he, div_mul_cancel₀ _ hk.ne']

private theorem delay_or_lower {Y : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous Y) (h₀ : Y a = 0) (hexp : ∀ s : ℝ≥0, exp (Y s) = X s ω)
    (he : 0 < e) :
    min (detectionDelay X a ω) (ENNReal.ofReal (exitAt Y a (a + 1) (-1) 1 - a)) ≤
      ENNReal.ofReal (exitAt Y a (a + 1) (-1) e - a) := by
  let τ := exitAt Y a (a + 1) (-1) e
  have hi : Y a ∈ Ioo (-1) e := by rw [h₀]; exact ⟨by norm_num, he⟩
  have ht : (a : ℝ) < τ := exitAt_gt hc (lt_add_one _) hi
  have hτ := exitAt_mem (lt_add_one (a : ℝ)).le Y (-1) e
  rcases exitAt_side hc (lt_add_one _) hi with h|h|h
  · exact min_le_of_right_le (ENNReal.ofReal_le_ofReal (by
      rw [h]
      linarith [(exitAt_mem (lt_add_one (a : ℝ)).le Y (-1) 1).2]))
  · have hle := exitAt_le (Y := Y) (l := -1) (r := 1) hτ (by rw [h]; simp)
    exact min_le_of_right_le (ENNReal.ofReal_le_ofReal (by linarith))
  · have ht₀ := a.coe_nonneg.trans ht.le
    have hs : a < τ.toNNReal := by rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht₀]
    have hh : 1 ≤ X τ.toNNReal ω := by
      rw [← hexp, Real.coe_toNNReal _ ht₀, show Y τ = e from h, ← exp_zero]
      exact Real.exp_le_exp.mpr he.le
    apply min_le_of_left_le
    refine iInf_le_of_le τ.toNNReal (iInf_le_of_le ⟨hs, hh⟩ ?_)
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hs.le, Real.coe_toNNReal _ ht₀]

private theorem vanishing_minimum {D L : Ω → ℝ≥0∞} {Z : ℕ → Ω → ℝ≥0∞}
    (hm : ∀ n, Measurable (Z n)) (hl : ∀ ω, 0 < L ω)
    (hle : ∀ n ω, min (D ω) (L ω) ≤ Z n ω)
    {M : ℕ → ℝ≥0∞} (hb : ∀ n, ∫⁻ ω, Z n ω ∂P ≤ M n)
    (hlim : Tendsto M atTop (𝓝 0)) : D =ᵐ[P] 0 := by
  let z := fun ω => ⨅ n, Z n ω
  have hz : Measurable z := Measurable.iInf hm
  have h0 : ∫⁻ ω, z ω ∂P = 0 := by
    apply le_antisymm _ zero_le
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      (lintegral_mono (fun ω => iInf_le (fun k => Z k ω) n)).trans (hb n))
  filter_upwards [(lintegral_eq_zero_iff hz).mp h0] with ω hω
  have h : min (D ω) (L ω) ≤ 0 := (le_iInf fun n => hle n ω).trans_eq hω
  exact le_antisymm ((min_le_iff.mp h).resolve_right (hl ω).not_ge) zero_le

/-- With positive clearance and noise parameters, nonnegative continuous input, and
a continuous adapted pre-Brownian driver with increments independent of the past,
the explicit process started at one has zero delay almost surely. The
infimum is over times strictly later than `a`. -/
theorem started_one_delay [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W) (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hf : Continuous f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hη : 0 < η) (hσ : 0 < σ) (a : ℝ≥0) :
    detectionDelay (started W f η σ a 1) a =ᵐ[P] 0 := by
  obtain ⟨k, C, hk, hC, heq⟩ := barrier_constants hη hσ
  let Y := logPath W f η σ a 1
  have hX : BoxPaths F W a (a + 1) σ 0 (logDrift f η σ) Y := by
    simpa only [log_one] using logPath_box hWc hWF hf hf0 one_pos η σ a (a + 1)
  have hc (ω) : Continuous (Y ω) := (hX.driven ω).path
  let e := fun n : ℕ => (1 : ℝ) / (n + 1)
  have he (n) : e n ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by unfold e; positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  let Z := fun n ω => ENNReal.ofReal (exitAt (Y ω) a (a + 1) (-1) (e n) - a)
  let L := fun ω => ENNReal.ofReal (exitAt (Y ω) a (a + 1) (-1) 1 - a)
  let M := fun n => ENNReal.ofReal (barrier C k (e n) 0)
  have ht := lt_add_one (a : ℝ)
  refine vanishing_minimum (Z := Z) (L := L) (M := M) ?_ ?_ ?_ ?_ ?_
  · exact fun n => ((exitAt_measurable hc hX.adapted ht.le (-1) (e n)).sub_const
      (a : ℝ)).ennreal_ofReal
  · intro ω
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (exitAt_gt (hc ω) ht (by rw [hX.start]; norm_num)))
  · exact fun n ω => delay_or_lower (hc ω) (hX.start ω) (exp_logPath hf0 one_pos W η σ a ω)
      (he n).1
  · intro n
    refine (barrier_test hf η σ C k (e n) a (a + 1)).duration_le hW hWF hInd hX a.coe_nonneg ht
      ⟨by norm_num, (he n).1⟩ ?_ ?_
    · intro s _ y hy
      exact mul_nonneg hC.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hy.2))))
    · exact fun s hs y hy => barrier_bound hf0 a.coe_nonneg hk (he n) hC heq s hs.1 y hy
  · have hcont : Continuous (fun z => barrier C k z 0) := by unfold barrier; fun_prop
    have H := ENNReal.tendsto_ofReal ((hcont.tendsto 0).comp
      (show Tendsto e atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat))
    simpa only [Function.comp_def, barrier, sub_zero, mul_zero, Real.exp_zero, sub_self,
      ENNReal.ofReal_zero] using! H

end

end Domains.Biology.CancerGenomics.DetectionDelay

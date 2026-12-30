/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.DyadicBounds
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

/-! # Picking a good time near either endpoint

An interval of length `δ` inside the time range can be chosen within distance `δ` of any
given time, including the endpoints. Use the first moment bound on the square there.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter

private lemma window {T δ t : ℝ} (ht : t ∈ Icc 0 T) (hδ : δ ∈ Ioc 0 T) :
    ∃ a : ℝ, 0 ≤ a ∧ a + δ ≤ T ∧ ∀ s ∈ Ioo a (a + δ), |t - s| ≤ δ := by
  let a := min t (T - δ)
  have ha : 0 ≤ a := le_min ht.1 (sub_nonneg.mpr hδ.2)
  have hb : a + δ ≤ T := (le_sub_iff_add_le).mp (min_le_right ..)
  have ht' : t - δ ≤ a := le_min (sub_le_self _ hδ.1.le) (by linarith [ht.2])
  have hat : a ≤ t := min_le_left ..
  refine ⟨a, ha, hb, fun s hs => abs_le.mpr ?_⟩
  constructor <;> linarith [hs.1, hs.2]

private lemma point_of_ae {s : Set ℝ} (hs : MeasurableSet s) (hpos : 0 < volume s)
    (hfin : volume s ≠ ⊤) {f : ℝ → ℝ} (hf : IntegrableOn f s volume)
    {P : ℝ → Prop} (hp : ∀ᵐ x ∂(volume.restrict s), P x) :
    ∃ x ∈ s, P x ∧ f x ≤ ⨍ y in s, f y := by
  by_contra hn
  have h := measure_le_setAverage_pos hpos.ne' hfin hf
  have hnull := ae_iff.mp ((ae_restrict_iff' hs).mp hp)
  apply h.ne'
  refine measure_mono_null ?_ hnull
  intro x hx
  change ¬(x ∈ s → P x)
  exact fun hP => hn ⟨x, hx.1, hP hx.1, hx.2⟩

/-- Given `t ∈ [0,T]` and `0 < δ ≤ T`, any property holding almost everywhere on `(0,T)`
holds at a point `s` of that open interval within distance `δ` of `t` where `δ f(s)²` is
at most the integral of `f²` on `(0,T)`, provided that square is integrable. -/
public theorem nearby_time {T δ t : ℝ} (ht : t ∈ Icc 0 T) (hδ : δ ∈ Ioc 0 T)
    {f : ℝ → ℝ} (hf : IntegrableOn (fun s => f s ^ 2) (Ioo 0 T) volume)
    {P : ℝ → Prop} (hp : ∀ᵐ x ∂(volume.restrict (Ioo 0 T)), P x) :
    ∃ s ∈ Ioo 0 T, P s ∧ |t - s| ≤ δ ∧ δ * f s ^ 2 ≤ ∫ y in Ioo 0 T, f y ^ 2 := by
  obtain ⟨a, ha, hb, hdist⟩ := window ht hδ
  have hsub := Ioo_subset_Ioo ha hb
  have hm : 0 < volume (Ioo a (a + δ)) := by
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_pos]
    exact hδ.1
  obtain ⟨s, hs, hP, hle⟩ := point_of_ae measurableSet_Ioo hm (by simp)
    (hf.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hp)
  refine ⟨s, hsub hs, hP, hdist s hs, ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioo, add_sub_cancel_left, max_eq_left hδ.1.le,
    smul_eq_mul, le_inv_mul_iff₀ hδ.1] at hle
  exact hle.trans (setIntegral_mono_set hf (Eventually.of_forall fun y => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hsub hx))

end MathlibExt.Analysis.BoxKernel

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # A scalar frequency argument

Before the first zero, integrate the logarithmic derivatives of the frequency and the
energy in that order. The second estimate prevents a finite-time zero.
-/

namespace MathlibExt.Analysis.SymmetricEnergy

open Set Filter MeasureTheory
open scoped Topology

variable {T s t : ℝ} {a e b : ℝ → ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)

private lemma log_ac (he : AbsolutelyContinuousOnInterval e s t)
    (hp : ∀ r ∈ uIcc s t, 0 < e r) :
    AbsolutelyContinuousOnInterval (fun r => Real.log (e r)) s t := by
  obtain ⟨x, hx, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc he.continuousOn
  obtain ⟨y, _, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc he.continuousOn
  have hlog : ContDiffOn ℝ 1 Real.log (Icc (e x) (e y)) :=
    Real.contDiffOn_log.mono fun _ hz => (lt_of_lt_of_le (hp x hx) hz.1).ne'
  obtain ⟨K, hK⟩ := hlog.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun _ hz => ⟨hmin hz, hmax hz⟩) he

private lemma increment_bound (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    (he : AbsolutelyContinuousOnInterval e s t) (hb : IntegrableOn b (Ioo 0 T))
    (hn : ∀ r, 0 ≤ b r) (hd : ∀ᵐ r ∂volume.restrict (Ioo s t), deriv e r ≤ b r) :
    e t - e s ≤ ∫ r in Ioo 0 T, b r := by
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp he.intervalIntegrable_deriv
  rw [← he.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  exact (integral_mono_ae hi (hb.mono_set hsub) hd).trans
    (setIntegral_mono_set hb (ae_of_all _ hn) (Eventually.of_forall fun _ h => hsub h))

private lemma frequency_bound (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    (he : AbsolutelyContinuousOnInterval e 0 T) (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hp : ∀ r ∈ Icc s t, 0 < e r) (hle : ∀ r ∈ Icc 0 T, e r ≤ a r)
    (hb : IntegrableOn b (Ioo 0 T)) (hn : ∀ r, 0 ≤ b r)
    (hd : ∀ᵐ r ∂τ, 0 < e r → deriv a r / a r - deriv e r / e r ≤ b r) :
    a t / e t ≤ Real.exp ((∫ r in Ioo 0 T, b r) + (Real.log (a s) - Real.log (e s))) := by
  have hsub := Icc_subset_Icc hs.1 ht.2
  have hu : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (hs.1.trans hs.2)]; exact hsub
  have hap (r : ℝ) (hr : r ∈ Icc s t) := (hp r hr).trans_le (hle r (hsub hr))
  have h₁ := log_ac (ha.mono hu) (by rw [uIcc_of_le ht.1]; exact hap)
  have h₂ := log_ac (he.mono hu) (by rw [uIcc_of_le ht.1]; exact hp)
  have h₃ := right_mem_Icc.mpr ht.1
  rw [← Real.log_le_iff_le_exp (div_pos (hap t h₃) (hp t h₃)),
    Real.log_div (hap t h₃).ne' (hp t h₃).ne', ← sub_le_iff_le_add]
  refine increment_bound hs ht (h₁.sub h₂) hb hn ?_
  have hm : volume.restrict (Ioo s t) ≤ τ := Measure.restrict_mono (Ioo_subset_Ioo hs.1 ht.2) le_rfl
  have da := (ha.mono hu).ae_differentiableAt
  have de := (he.mono hu).ae_differentiableAt
  filter_upwards [ae_mono hm hd, ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae da,
    ae_restrict_of_ae de] with r hr hst hda hde
  have hr' := Ioo_subset_Icc_self hst
  have hu' : r ∈ uIcc s t := by rwa [uIcc_of_le ht.1]
  rw [(((hda hu').hasDerivAt.log (hap r hr').ne').sub
    ((hde hu').hasDerivAt.log (hp r hr').ne')).deriv]
  exact hr (hp r hr')

private lemma energy_lower (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T)
    (he : AbsolutelyContinuousOnInterval e 0 T) (hp : ∀ r ∈ Icc s t, 0 < e r)
    (hb : IntegrableOn b (Ioo 0 T)) (hn : ∀ r, 0 ≤ b r)
    (hd : ∀ᵐ r ∂τ, 0 < e r → -(deriv e r / e r) ≤ 1 + (2 + b r) * (a r / e r))
    {M : ℝ} (hM : 0 ≤ M) (hq : ∀ r ∈ Icc s t, a r / e r ≤ M) :
    Real.exp (Real.log (e s) - ∫ r in Ioo 0 T, (1 + (2 + b r) * M)) ≤ e t := by
  have hu : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (hs.1.trans hs.2)]; exact Icc_subset_Icc hs.1 ht.2
  have he' := he.mono hu
  have hl := log_ac he' (by rw [uIcc_of_le ht.1]; exact hp)
  let g r := 1 + (2 + b r) * M
  have hg : IntegrableOn g (Ioo 0 T) := (integrable_const _).add
    (((integrable_const _).add hb.integrable).mul_const M)
  have hn' (r : ℝ) : 0 ≤ g r := by have := hn r; unfold g; positivity
  have hder : ∀ᵐ r ∂volume.restrict (Ioo s t), deriv (-(fun r => Real.log (e r))) r ≤ g r := by
    have hm : volume.restrict (Ioo s t) ≤ τ :=
      Measure.restrict_mono (Ioo_subset_Ioo hs.1 ht.2) le_rfl
    filter_upwards [ae_mono hm hd, ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae he'.ae_differentiableAt] with r hr hst hde
    have hr' := Ioo_subset_Icc_self hst
    have hu' : r ∈ uIcc s t := by rwa [uIcc_of_le ht.1]
    rw [((hde hu').hasDerivAt.log (hp r hr').ne').neg.deriv]
    exact (hr (hp r hr')).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hq r hr') (add_nonneg zero_le_two (hn r))))
  have h := increment_bound hs ht hl.neg hg hn' hder
  rw [← Real.le_log_iff_exp_le (hp t (right_mem_Icc.mpr ht.1))]
  simp only [Pi.neg_apply, g] at h
  linarith

/-- On `[0,T]` let absolutely continuous `e,a` satisfy `0 ≤ e ≤ a` and `e(T) = 0`.
For a nonnegative function `b` integrable on `(0,T)`, suppose that almost everywhere
where `e > 0` the logarithmic derivative of `a/e` is at most `b` and that of `1/e`
is at most `1 + (2 + b) a/e`. Then `e` vanishes throughout `[0,T]`. -/
public theorem frequency_zero (he : AbsolutelyContinuousOnInterval e 0 T)
    (ha : AbsolutelyContinuousOnInterval a 0 T) (hpos : ∀ r ∈ Icc 0 T, 0 ≤ e r)
    (hle : ∀ r ∈ Icc 0 T, e r ≤ a r) (hz : e T = 0) (hb : IntegrableOn b (Ioo 0 T))
    (hn : ∀ r, 0 ≤ b r)
    (hd : ∀ᵐ r ∂τ, 0 < e r → deriv a r / a r - deriv e r / e r ≤ b r ∧
      -(deriv e r / e r) ≤ 1 + (2 + b r) * (a r / e r)) : ∀ r ∈ Icc 0 T, e r = 0 := by
  intro s hs
  by_contra hne
  have hc : ContinuousOn e (Icc 0 T) := by
    simpa [uIcc_of_le (hs.1.trans hs.2)] using he.continuousOn
  have hpos₀ := lt_of_le_of_ne (hpos s hs) (Ne.symm hne)
  obtain ⟨u, hu₀, hzero, hlt⟩ := ContinuousOn.exists_first_eq (e := 0) hs.2
    (hc.mono (Icc_subset_Icc_left hs.1)).neg (neg_lt_zero.mpr hpos₀) (by simp [hz])
  have hu0 : e u = 0 := neg_eq_zero.mp hzero
  have hu : u ∈ Ioc s T := ⟨hu₀.1.lt_of_ne (by rintro rfl; exact hpos₀.ne' hu0), hu₀.2⟩
  have hp (r : ℝ) (hr : r ∈ Ico s u) : 0 < e r := neg_lt_zero.mp (hlt r hr)
  let M := Real.exp ((∫ r in Ioo 0 T, b r) + (Real.log (a s) - Real.log (e s)))
  have hm : 0 ≤ M := (Real.exp_pos _).le
  have hq (t : ℝ) (ht : t ∈ Ico s u) : a t / e t ≤ M :=
    frequency_bound hs ⟨ht.1, ht.2.le.trans hu.2⟩ he ha
      (fun r hr => hp r ⟨hr.1, hr.2.trans_lt ht.2⟩) hle hb hn
      (hd.mono fun _ h hp => (h hp).1)
  let c := Real.exp (Real.log (e s) - ∫ r in Ioo 0 T, (1 + (2 + b r) * M))
  have hl : ∀ᶠ t in 𝓝[<] u, c ≤ e t := by
    filter_upwards [Ico_mem_nhdsLT hu.1] with t ht
    have hsub : Icc s t ⊆ Ico s u := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
    exact energy_lower hs ⟨ht.1, ht.2.le.trans hu.2⟩ he (fun r hr => hp r (hsub hr)) hb hn
      (hd.mono fun _ h hp => (h hp).2) hm (fun r hr => hq r (hsub hr))
  have hc' : Tendsto e (𝓝[<] u) (𝓝 (e u)) := by
    refine (hc u ⟨hs.1.trans hu.1.le, hu.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Ico_mem_nhdsLT hu.1) fun _ h => ⟨hs.1.trans h.1, h.2.le.trans hu.2⟩
  have he' := ge_of_tendsto hc' hl
  rw [hu0] at he'
  exact (Real.exp_pos _).not_ge he'

end MathlibExt.Analysis.SymmetricEnergy

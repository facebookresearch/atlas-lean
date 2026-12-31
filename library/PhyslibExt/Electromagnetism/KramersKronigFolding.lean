/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.KramersKronigBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Folding a principal value onto positive frequencies

Reflection at a positive pole leaves a regular correction over the excluded interval.

## i. Overview

At a positive pole, reflection leaves a regular integral over the excluded
interval. Keeping this term at finite radius avoids double-counting the missing
segment. Its length tends to zero and the reflected kernel is continuous there.

## ii. Key results

* `fold_identity` isolates the finite-radius correction.
* `fold_limit` transfers a full-line limit to a positive-frequency limit.

## iii. Table of contents

* A. Finite cutoffs
* B. Vanishing of the regular correction

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

variable {f g : ℝ → ℝ} {c : ℝ}

/-! ## A. Finite cutoffs -/

/-- Positive-frequency window with an open interval excluded at the pole. -/
@[expose] public noncomputable def halfPV (g : ℝ → ℝ) (ω : ℝ) : ℝ × ℝ → ℝ :=
  fun p => ∫ x in Icc 0 p.2 \ Ioo (|ω| - p.1) (|ω| + p.1), g x

/-- Move from a closed segment to the interval-integral convention. -/
private lemma segment {a b : ℝ} (h : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le h]

/-- Split the excluded set into two disjoint closed intervals, keeping both endpoints. -/
private lemma split_domain {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R) :
    Icc 0 R \ Ioo a b = Icc 0 a ∪ Icc b R := by
  ext x
  simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, mem_union]
  constructor
  · rintro ⟨⟨hx, hR⟩, h⟩
    rcases le_or_gt x a with hxa | hax
    · exact Or.inl ⟨hx, hxa⟩
    · exact Or.inr ⟨le_of_not_gt (fun hxb => h ⟨hax, hxb⟩), hR⟩
  · rintro (⟨hx, hxa⟩ | ⟨hbx, hR⟩)
    · exact ⟨⟨hx, hxa.trans (hab.le.trans hb)⟩, fun h => (not_lt.mpr hxa) h.1⟩
    · exact ⟨⟨ha.trans (hab.le.trans hbx), hR⟩, fun h => (not_lt.mpr hbx) h.2⟩

/-- Exact folding identity for a single pole. The extra integral is regular at ω. -/
public lemma fold_identity {K : ℝ → ℝ} (hK : ∀ x, x ≠ ω → ContinuousAt K x)
    (hpair : ∀ x, 0 ≤ x → x ≠ ω → c * g x = K x + K (-x))
    (hω : 0 < ω) {a b : ℝ} (ha : 0 ≤ a) (haω : a < ω) (hωb : ω < b) (hb : b ≤ R) :
    c * (∫ x in Icc 0 R \ Ioo a b, g x) =
      (∫ x in -R..a, K x) + (∫ x in b..R, K x) - (∫ x in a..b, K (-x)) := by
  have hab := haω.trans hωb
  have hR := ha.trans (hab.le.trans hb)
  have h₀ : ContinuousOn K (Icc (-R) 0) :=
    continuousOn_of_forall_continuousAt fun x hx => hK x (ne_of_lt (hx.2.trans_lt hω))
  have h₁ : ContinuousOn K (Icc 0 a) :=
    continuousOn_of_forall_continuousAt fun x hx => hK x (ne_of_lt (hx.2.trans_lt haω))
  have h₂ : ContinuousOn K (Icc b R) :=
    continuousOn_of_forall_continuousAt fun x hx => hK x (ne_of_gt (hωb.trans_le hx.1))
  have hm : ∀ {u v : ℝ}, 0 ≤ u → ContinuousOn (fun x => K (-x)) (Icc u v) := by
    intro u v hu
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact (hK _ (ne_of_lt ((neg_nonpos.mpr (hu.trans hx.1)).trans_lt hω))).comp
      continuous_neg.continuousAt
  have m₁ := hm (v := a) le_rfl
  have m₂ := hm (v := R) (ha.trans hab.le)
  have m₃ := hm (v := b) ha
  have hd : Disjoint (Icc 0 a) (Icc b R) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_le.mpr hab) (h₂.1.trans h₁.2)
  rw [split_domain ha hab hb, ← integral_const_mul]
  have he : EqOn (fun x => c * g x) (fun x => K x + K (-x)) (Icc 0 a ∪ Icc b R) := by
    rintro x (hx | hx)
    · exact hpair x hx.1 (ne_of_lt (hx.2.trans_lt haω))
    · exact hpair x (ha.trans (hab.le.trans hx.1)) (ne_of_gt (hωb.trans_le hx.1))
  rw [setIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) he,
    setIntegral_union (f := fun x => K x + K (-x)) hd measurableSet_Icc
      (h₁.add m₁).integrableOn_Icc (h₂.add m₂).integrableOn_Icc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_add (segment ha h₁) (segment ha m₁),
    intervalIntegral.integral_add (segment hb h₂) (segment hb m₂),
    ← intervalIntegral.integral_add_adjacent_intervals
      (segment (neg_nonpos.mpr hR) h₀) (segment ha h₁)]
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := R) K
  rw [neg_zero] at hneg
  rw [← hneg, ← intervalIntegral.integral_add_adjacent_intervals
    (segment (ha.trans hab.le) (hm le_rfl)) (segment hb m₂),
    ← intervalIntegral.integral_add_adjacent_intervals (segment ha m₁) (segment hab.le m₃)]
  ring

/-! ## B. Vanishing of the regular correction -/

/-- A symmetric integral of a function continuous at the center tends to zero. -/
private lemma gap_limit (hf : ContinuousAt f ω) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in ω - p.1..ω + p.1, f x) cutoffs (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
  have ht : Tendsto (fun p : ℝ × ℝ => p.1) cutoffs (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun p : ℝ × ℝ => (1 + ‖f ω‖) * (2 * p.1)) cutoffs (𝓝 0) := by
    simpa using (ht.const_mul 2).const_mul (1 + ‖f ω‖)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventual_cutoffs hδ 0] with p hp
  obtain ⟨⟨hε, hε'⟩, _⟩ := hp
  have hle : ω - p.1 ≤ ω + p.1 := by linarith
  rw [show 2 * p.1 = |ω + p.1 - (ω - p.1)| by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hle]
  intro x hx
  have hd : dist x ω < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hd' := h hd
  rw [dist_eq_norm] at hd'
  exact (norm_le_norm_sub_add (f x) (f ω)).trans (add_le_add_left hd'.le _)

/-- Transfer a principal value to the folded, positive-frequency kernel. -/
public lemma fold_limit (hf : Continuous f) (hω : 0 < ω) (hc : c ≠ 0)
    (hpair : ∀ x, 0 ≤ x → x ≠ ω → c * g x = f x / (x - ω) + f (-x) / (-x - ω))
    {y : ℝ} (h : Tendsto (fullPV f ω) cutoffs (𝓝 y)) :
    Tendsto (halfPV g ω) cutoffs (𝓝 (y / c)) := by
  let K : ℝ → ℝ := fun x => f x / (x - ω)
  have hK : ∀ x, x ≠ ω → ContinuousAt K x :=
    fun _ hx => hf.continuousAt.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hx)
  have hm : ContinuousAt (fun x => K (-x)) ω :=
    (hK (-ω) (by linarith)).comp continuous_neg.continuousAt
  have ht := (h.sub (gap_limit hm)).div_const c
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventual_cutoffs hω (ω + ω)] with p hp
  obtain ⟨⟨hε, hε'⟩, hR⟩ := hp
  rw [div_eq_iff hc, mul_comm (halfPV _ _ _)]
  unfold halfPV fullPV
  rw [abs_of_pos hω]
  exact (fold_identity hK hpair hω (by linarith) (by linarith) (by linarith)
    (by linarith)).symm

end Electromagnetism.KramersKronig

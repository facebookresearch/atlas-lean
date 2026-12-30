/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.InspectionParadox
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Topology.Order.LeftRightLim

/-!
# Age and excess life of a renewal process

The gap with index `i` starts at epoch `i` and ends at epoch `i + 1`. The count includes
renewals at the observation time. A new interval therefore begins at each renewal on
paths with strictly positive gaps.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory.RenewalProcess
open PoissonProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable (p : RenewalProcess P) (ω : Ω)

/-- At nonnegative time `t`, the age is the time since the last renewal, including the
initial epoch at zero. For negative times the count is evaluated at zero. The count
defaults to zero if infinitely many renewals have occurred by the observation time.

Source: [Robert Gallager, *Discrete Stochastic Processes* (MIT 6.262, 2011, Chapter 4,
residual life, age and duration)][gallager2011discrete] (not read; unverified). -/
noncomputable def age (t : ℝ) : ℝ :=
  t - arrivalTime p.gap (count p.gap t.toNNReal ω) ω

/-- At nonnegative time `t`, the excess life is the time remaining until the next renewal.
For negative times the count is evaluated at zero. If infinitely many renewals have
occurred by the observation time, the count defaults to zero.

Source: [Robert Gallager, *Discrete Stochastic Processes* (MIT 6.262, 2011, Chapter 4,
residual life, age and duration)][gallager2011discrete] (not read; unverified). -/
noncomputable def excessLife (t : ℝ) : ℝ :=
  arrivalTime p.gap (count p.gap t.toNNReal ω + 1) ω - t

/-- Age plus excess life is the difference of the two successive epochs selected by the
count and equals the existing `coveringLength`, including under its default conventions. -/
theorem age_add_excessLife (t : ℝ) :
    let i := count p.gap t.toNNReal ω
    p.age ω t + p.excessLife ω t = arrivalTime p.gap (i + 1) ω - arrivalTime p.gap i ω ∧
    p.age ω t + p.excessLife ω t = p.coveringLength ω t := by
  simp only [age, excessLife, coveringLength, arrivalTime_succ]
  constructor <;> abel

/-- Throughout the half-open interval from epoch `i` to epoch `i + 1`, the count is `i`,
age and excess life are affine with slopes one and minus one, respectively, and the
covering length is the gap at index `i`. -/
theorem age_excessLife_of_mem_Ico {i : ℕ} {t : ℝ}
    (ht : t ∈ Ico (arrivalTime p.gap i ω) (arrivalTime p.gap (i + 1) ω)) :
    count p.gap t.toNNReal ω = i ∧ p.age ω t = t - arrivalTime p.gap i ω ∧
      p.excessLife ω t = arrivalTime p.gap (i + 1) ω - t ∧
      p.coveringLength ω t = p.gap i ω := by
  have h0 : 0 ≤ arrivalTime p.gap i ω := by
    simpa using arrivalTime_mono _ ω (p.gap_nonneg · ω) (Nat.zero_le i)
  have hc : count p.gap t.toNNReal ω = i := by
    apply count_of_gap _ _ _ (p.gap_nonneg · ω)
    rw [Real.coe_toNNReal _ (h0.trans ht.1)]
    exact ht
  simp only [age, excessLife, coveringLength, hc, and_self]

/-- On a path with strictly positive gaps, at epoch `i` (including zero) the count is `i`,
age resets to zero, and both excess life and covering length equal the new gap. -/
theorem age_excessLife_at_arrivalTime (hpos : ∀ i, 0 < p.gap i ω) (i : ℕ) :
    let t := arrivalTime p.gap i ω
    count p.gap t.toNNReal ω = i ∧ p.age ω t = 0 ∧ p.excessLife ω t = p.gap i ω ∧
      p.coveringLength ω t = p.gap i ω := by
  have hi := arrivalTime_strictMono hpos (Nat.lt_succ_self i)
  simpa only [arrivalTime_succ, add_sub_cancel_left, sub_self] using
    p.age_excessLife_of_mem_Ico ω (i := i) ⟨le_rfl, hi⟩

/-- Just before epoch `i + 1` on a path with strictly positive gaps, age and covering length
tend to the ending gap at index `i`, and excess life tends to zero. -/
theorem tendsto_age_excessLife_left (hpos : ∀ i, 0 < p.gap i ω) (i : ℕ) :
    let t := arrivalTime p.gap (i + 1) ω
    Tendsto (p.age ω) (𝓝[<] t) (𝓝 (p.gap i ω)) ∧
    Tendsto (p.excessLife ω) (𝓝[<] t) (𝓝 0) ∧
    Tendsto (p.coveringLength ω) (𝓝[<] t) (𝓝 (p.gap i ω)) := by
  let t := arrivalTime p.gap (i + 1) ω
  have hm : Ico (arrivalTime p.gap i ω) t ∈ 𝓝[<] t :=
    Ico_mem_nhdsLT (arrivalTime_strictMono hpos (Nat.lt_succ_self i))
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · have ha := ht.sub_const (arrivalTime p.gap i ω)
    rw [show t - arrivalTime p.gap i ω = p.gap i ω by
      simp [t, arrivalTime_succ]] at ha
    exact ha.congr' (by filter_upwards [hm] with s hs using
      (p.age_excessLife_of_mem_Ico ω hs).2.1.symm)
  · have he := ht.const_sub t
    rw [sub_self] at he
    exact he.congr' (by filter_upwards [hm] with s hs using
      (p.age_excessLife_of_mem_Ico ω hs).2.2.1.symm)
  · exact tendsto_const_nhds.congr' (by filter_upwards [hm] with s hs using
      (p.age_excessLife_of_mem_Ico ω hs).2.2.2.symm)

private theorem bracket (hd : Tendsto (fun i => arrivalTime p.gap i ω) atTop atTop)
    (t : ℝ≥0) :
    IsGreatest {i | arrivalTime p.gap i ω ≤ t} (count p.gap t ω) ∧
      (t : ℝ) < arrivalTime p.gap (count p.gap t ω + 1) ω := by
  obtain ⟨i, _, hi⟩ := hd.exists_le_lt_succ (a := 0) (x := (t : ℝ)) (by simp)
  rw [count_of_gap _ _ _ (p.gap_nonneg · ω) i hi]
  refine ⟨⟨hi.1, ?_⟩, hi.2⟩
  intro j hj
  by_contra! hij
  exact hi.2.not_ge ((arrivalTime_mono _ _ (p.gap_nonneg · ω) hij).trans hj)

private theorem cadlag_count (hd : Tendsto (fun i => arrivalTime p.gap i ω) atTop atTop) :
    IsCadlag (fun t : ℝ => count p.gap t.toNNReal ω) := by
  have hm : Monotone fun t : ℝ => count p.gap t.toNNReal ω := by
    intro s t hst
    exact (bracket p ω hd t.toNNReal).1.2
      ((bracket p ω hd s.toNNReal).1.1.trans
        (NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hst)))
  refine ⟨fun t => ?_, fun t => ⟨_, hm.tendsto_leftLim t⟩⟩
  have ht := bracket p ω hd t.toNNReal
  have hc : Continuous (fun x : ℝ => (x.toNNReal : ℝ)) := by fun_prop
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,
    hc.continuousWithinAt.eventually (eventually_lt_nhds ht.2)] with s hs hu
  symm
  exact count_of_gap _ _ _ (p.gap_nonneg · ω) _
    ⟨ht.1.1.trans (NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (le_of_lt hs))), hu⟩

/-- Two paths with identical gap sequences have identical age, excess life, and covering
length at every observation time. -/
theorem age_excessLife_eq_of_gap_eq {ω' : Ω} (h : ∀ i, p.gap i ω = p.gap i ω') :
    p.age ω = p.age ω' ∧ p.excessLife ω = p.excessLife ω' ∧
    p.coveringLength ω = p.coveringLength ω' := by
  have he (i) : arrivalTime p.gap i ω = arrivalTime p.gap i ω' := by
    simp only [arrivalTime, h]
  have hc (t) : count p.gap t ω = count p.gap t ω' := by simp only [count, he]
  refine ⟨?_, ?_, ?_⟩ <;> funext t <;> simp only [age, excessLife, coveringLength, hc, he, h]

/-- For an ordinary renewal process with almost surely positive first gap and finite
positive mean, almost surely every gap is positive and the epochs diverge. On the same
event, the count starts at zero and is the greatest index reached by each nonnegative
time. Age lies between zero and that time, excess life and covering length are positive,
and all three paths are right-continuous with left limits. The mean condition specifies
the positive recurrent setting, although these path properties only need positive gaps.

Source: [Robert Gallager, *Discrete Stochastic Processes* (MIT 6.262, 2011, Chapter 4,
residual life, age and duration)][gallager2011discrete] (not read; unverified). -/
theorem ae_age_excessLife (hpos : ∀ᵐ ω ∂P, 0 < p.gap 0 ω)
    (_hmean : p.IsPositiveRecurrent) :
    ∀ᵐ ω ∂P, (∀ i, 0 < p.gap i ω) ∧
      Tendsto (fun i => arrivalTime p.gap i ω) atTop atTop ∧
      count p.gap 0 ω = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        let i := count p.gap t.toNNReal ω
        IsGreatest {j | arrivalTime p.gap j ω ≤ t} i ∧
        arrivalTime p.gap i ω ≤ t ∧ t < arrivalTime p.gap (i + 1) ω ∧
        p.age ω t ∈ Icc 0 t ∧ 0 < p.excessLife ω t ∧ 0 < p.coveringLength ω t) ∧
      IsCadlag (p.age ω) ∧ IsCadlag (p.excessLife ω) ∧ IsCadlag (p.coveringLength ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i, 0 < p.gap i ω :=
    ae_all_iff.mpr fun i => (p.identDistrib_gap i).symm.ae_snd (p := (0 < ·)) measurableSet_Ioi hpos
  filter_upwards [hall, p.ae_tendsto_arrivalTime] with ω hp hd
  have hc := cadlag_count p ω hd
  have hs (f : ℕ → ℝ) : IsCadlag (fun t : ℝ => f (count p.gap t.toNNReal ω)) :=
    hc.continuous_comp (continuous_of_discreteTopology (f := f))
  refine ⟨hp, hd, ?_, ?_, continuous_id.isCadlag.sub (hs (fun i => arrivalTime p.gap i ω)),
    (hs (fun i => arrivalTime p.gap (i + 1) ω)).sub continuous_id.isCadlag,
    hs (fun i => p.gap i ω)⟩
  · simpa using (p.age_excessLife_at_arrivalTime ω hp 0).1
  · intro t ht i
    have hb : IsGreatest {j | arrivalTime p.gap j ω ≤ t} i ∧
        t < arrivalTime p.gap (i + 1) ω := by
      simpa only [Real.coe_toNNReal _ ht] using bracket p ω hd t.toNNReal
    have h0 : 0 ≤ arrivalTime p.gap i ω := by
      simpa using arrivalTime_mono _ ω (p.gap_nonneg · ω) (Nat.zero_le i)
    exact ⟨hb.1, hb.1.1, hb.2, ⟨sub_nonneg.mpr hb.1.1, sub_le_self _ h0⟩,
      sub_pos.mpr hb.2, hp i⟩

end ProbabilityTheory.RenewalProcess

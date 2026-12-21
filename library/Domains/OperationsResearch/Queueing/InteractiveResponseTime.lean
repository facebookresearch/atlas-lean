/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.OperationsResearch.Queueing.OperationalQuantities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

/-! # Response time and think time of an interactive population -/

public section

open MeasureTheory Set

namespace OperationsResearch.Queueing.ObservationInterval

/-- **The interactive response time law.**
During an observation of length $T>0$ with $C>0$ completed interactions, each of $N$ users
is either waiting for a response or thinking. The waiting times are measurable within the
observation interval, and their total is the observed accumulated time in the system; all
remaining time in the interval is thinking time. Let $R$ and $Z$ be the respective accumulated
times over all users, each divided by $C$. With throughput $X=C/T$, the observed average
residence time is $R$, and $N=X(R+Z)$, or equivalently $R=N/X-Z$.

Source: E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System
Performance: Computer System Analysis Using Queueing Network Models*,
[Chapter 3, §3.3, p. 46, Response Time Law](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_03.pdf#page=7). -/
theorem interactive_response_time_law {ι : Type*} (o : ObservationInterval ι)
    (hC : 0 < o.completions) {N : ℕ} (waiting : Fin N → Set ℝ)
    (hw : ∀ i, NullMeasurableSet (waiting i) (volume.restrict (Ioc 0 o.duration)))
    (hacc : o.accumulatedTime = ∑ i, (volume.restrict (Ioc 0 o.duration)).real (waiting i)) :
    let R := o.accumulatedTime / o.completions
    let Z := (∑ i, (volume.restrict (Ioc 0 o.duration)).real (waiting i)ᶜ) / o.completions
    o.residenceTime = some R ∧ (N : ℝ) = o.throughput * (R + Z) ∧
      R = N / o.throughput - Z := by
  intro R Z
  let μ := volume.restrict (Ioc 0 o.duration)
  have whole : μ.real univ = o.duration := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le o.duration_pos.le, sub_zero]
  have partition (i) : μ.real (waiting i) + μ.real (waiting i)ᶜ = o.duration := by
    rw [measureReal_compl₀ (hw i), whole, add_sub_cancel]
  have time : o.accumulatedTime + (∑ i, μ.real (waiting i)ᶜ) = N * o.duration := by
    rw [hacc, ← Finset.sum_add_distrib]
    calc (∑ i, (μ.real (waiting i) + μ.real (waiting i)ᶜ)) = ∑ _ : Fin N, o.duration :=
           Finset.sum_congr rfl fun i _ ↦ partition i
         _ = _ := by simp
  have hc : (o.completions : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hX : o.throughput ≠ 0 := div_ne_zero hc o.duration_pos.ne'
  have law : (N : ℝ) = o.throughput * (R + Z) := by
    change (N : ℝ) = (o.completions / o.duration : ℝ) *
      (o.accumulatedTime / o.completions + (∑ i, μ.real (waiting i)ᶜ) / o.completions)
    rw [← add_div, time]; field_simp [hc, o.duration_pos.ne']
  refine ⟨by simp [residenceTime, hC.ne', R], law, ?_⟩
  exact eq_sub_of_add_eq ((eq_div_iff hX).mpr ((mul_comm ..).trans law.symm))

end OperationsResearch.Queueing.ObservationInterval

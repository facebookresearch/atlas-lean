/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An endpoint of the delayed auditory streaming model

A tone of strength exactly equal to the firing threshold does not overcome strictly positive
residual inhibition. Exponential decay can therefore keep both populations silent at every
finite time, even for coupling strengths that support the active equilibrium.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.AuditoryStreaming

open Set Filter
open scoped Topology

/-- For real threshold `θ` and input `x`, the firing gain is one if `θ ≤ x`, zero otherwise.
Sources: Ferrario and Rankin, *Auditory streaming emerges from fast excitation and slow delayed
inhibition* (2021), Eq. (1), <https://doi.org/10.1186/s13408-021-00106-2>. -/
noncomputable def firingGain (θ x : ℝ) : ℝ := if θ ≤ x then 1 else 0

/-- A train of closed pulses of height `1/2` and duration `1/4`. The first onset is at real
phase `p`; successive onsets are two time units apart. At real time `t` its value is the sum
over `k ≥ 0` of the pulses on `[2k + p, 2k + p + 1/4]`. Phases zero and one give the A and B
drives when `TR = 1`, `TD = 1/4`, `c = 1/2` and `d = 0`.
Sources: Ferrario and Rankin (2021), Eq. (2), <https://doi.org/10.1186/s13408-021-00106-2>. -/
noncomputable def thresholdTone (p t : ℝ) : ℝ :=
  ∑' k : ℕ, if t ∈ Icc (2 * (k : ℝ) + p) (2 * (k : ℝ) + p + 1 / 4) then 1 / 2 else 0

/-- If `k` is a natural number and `t ∈ [2k + p, 2k + p + 1/4]`, the pulse train of phase
`p` equals `1/2` at `t`, including both endpoints. No other pulse contributes.
Sources: Derived here from Ferrario and Rankin (2021), Eq. (2),
<https://doi.org/10.1186/s13408-021-00106-2>. -/
theorem thresholdTone_on {p t : ℝ} {k : ℕ}
    (ht : t ∈ Icc (2 * (k : ℝ) + p) (2 * (k : ℝ) + p + 1 / 4)) : thresholdTone p t = 1 / 2 := by
  have hoff (j : ℕ) (hj : j ≠ k) : t ∉ Icc (2 * (j : ℝ) + p) (2 * (j : ℝ) + p + 1 / 4) := by
    intro h
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hstep : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [ht.1, h.2]
    · have hstep : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [h.1, ht.2]
  have hs := hasSum_single (f := fun j : ℕ =>
    if t ∈ Icc (2 * (j : ℝ) + p) (2 * (j : ℝ) + p + 1 / 4) then (1 / 2 : ℝ) else 0)
    k (fun j hj => ite_eq_right (hoff j hj))
  simpa only [thresholdTone, ite_eq_left ht] using hs.tsum_eq

private theorem thresholdTone_le (p t : ℝ) : thresholdTone p t ≤ 1 / 2 := by
  by_cases h : ∃ k : ℕ, t ∈ Icc (2 * (k : ℝ) + p) (2 * (k : ℝ) + p + 1 / 4)
  · obtain ⟨k, hk⟩ := h
    exact (thresholdTone_on hk).le
  · have hoff (k : ℕ) : t ∉ Icc (2 * (k : ℝ) + p) (2 * (k : ℝ) + p + 1 / 4) :=
      fun hk => h ⟨k, hk⟩
    simp only [thresholdTone, hoff, ↓reduceIte, tsum_zero]
    norm_num

/-- With positive time constants `τ, τi`, the four real traces solve the delayed system for
`t ≥ 0` if each rate has derivative `(-u + H(a uOther - b sOther(t-D) + i))/τ` and each
synapse has derivative `H(u)(1-s)/τ - s/τi`. The A and B drives are `iA` and `iB`; histories
are supplied by the same traces. This predicate asserts pointwise classical equations and
places no other restrictions on the real parameters, traces, or histories.
Sources: Ferrario and Rankin (2021), Eq. (1), <https://doi.org/10.1186/s13408-021-00106-2>. -/
def IsStreamingTrajectory (θ a b D : ℝ) (τ τi : Ioi (0 : ℝ))
    (iA iB uA uB sA sB : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivAt uA ((-uA t + firingGain θ (a * uB t - b * sB (t - D) + iA t)) / τ.val) t ∧
    HasDerivAt uB ((-uB t + firingGain θ (a * uA t - b * sA (t - D) + iB t)) / τ.val) t ∧
    HasDerivAt sA (firingGain θ (uA t) * (1 - sA t) / τ.val - sA t / τi.val) t ∧
    HasDerivAt sB (firingGain θ (uB t) * (1 - sB t) / τ.val - sB t / τi.val) t

/-- Set `θ=c=1/2`, `d=0`, `a=2`, `b=1`, `D=1/2`, `τi=TR=1`, and `TD=1/4`. Take zero
firing rates and equal synapses `s(t)=exp(-(t+1/2))`. The synapses lie in `(0,1]` from
`-D` onward. The same traces solve the four equations on `t ≥ 0` for **every** `τ > 0`.
Both gains in the fast algebraic rate equations are zero at every `t ≥ 0`, and the constant
zero firing rate does not converge to one as time tends to infinity.
Sources: Derived here from Ferrario and Rankin (2021), Eqs. (1), (2), (5); compare the case
`c = θ` in Remark 2.1, <https://doi.org/10.1186/s13408-021-00106-2>. -/
theorem silent_trajectory_at_threshold :
    let s : ℝ → ℝ := fun t => Real.exp (-(t + 1 / 2))
    (∀ t ≥ -(1 / 2 : ℝ), s t ∈ Ioc 0 1) ∧
    (∀ τ : Ioi (0 : ℝ), IsStreamingTrajectory (1 / 2) 2 1 (1 / 2) τ ⟨1, one_pos⟩
      (thresholdTone 0) (thresholdTone 1) (fun _ => 0) (fun _ => 0) s s) ∧
    (∀ t ≥ (0 : ℝ), ∀ p ∈ ({0, 1} : Set ℝ),
      firingGain (1 / 2) (2 * 0 - 1 * s (t - 1 / 2) + thresholdTone p t) = 0) ∧
    ¬ Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 1) := by
  dsimp only
  let s : ℝ → ℝ := fun t => Real.exp (-(t + 1 / 2))
  have hoff (p t : ℝ) : firingGain (1 / 2)
      (2 * 0 - 1 * s (t - 1 / 2) + thresholdTone p t) = 0 := by
    apply ite_eq_right
    have hpos : 0 < s (t - 1 / 2) := Real.exp_pos _
    linarith [thresholdTone_le p t]
  refine ⟨?_, ?_, fun t _ p _ => hoff p t, ?_⟩
  · intro t ht
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  · intro τ t _
    have hrate (p : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℝ))
        ((-0 + firingGain (1 / 2) (2 * 0 - 1 * s (t - 1 / 2) + thresholdTone p t)) / τ.val) t := by
      rw [hoff]
      simpa only [neg_zero, add_zero, zero_div] using (hasDerivAt_const t (0 : ℝ))
    have hder : HasDerivAt s (-s t) t := by
      simpa [s] using (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).neg.exp)
    have hz : firingGain (1 / 2) 0 = 0 := ite_eq_right (by norm_num)
    have hsyn : HasDerivAt s (firingGain (1 / 2) 0 * (1 - s t) / τ.val - s t / 1) t := by
      simpa only [hz, zero_mul, zero_div, div_one, zero_sub] using hder
    exact ⟨hrate 0, hrate 1, hsyn, hsyn⟩
  · intro h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

end Domains.Biology.Neuroscience.AuditoryStreaming

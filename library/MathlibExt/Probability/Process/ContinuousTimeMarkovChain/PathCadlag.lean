/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Topology.Order.Cadlag

/-!
# Càdlàg paths of finite continuous-time Markov chains

For every matrix `Q` and every topology on the state space, the path `ctmcPath Q i ω` of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path` is càdlàg when its jump times
tend to infinity. For a rate matrix `Q` on a finite state space, this holds for almost every step
sequence, by non-explosion (`ProbabilityTheory.IsRateMatrix.ae_tendsto_ctmcJumpTime`). On a
finite state space with the discrete measurable structure, the step sequences whose jump times
tend to infinity form a measurable set.
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} {Q : Matrix ι ι ℝ}

/-- When the jump times `T n` tend to infinity, every time `t` lies in an interval
`[T n, T (n + 1))` between consecutive jump times. This is a corollary of
`Nat.exists_not_and_succ_of_not_zero_of_exists`, applied to the indices `n` with `t < T n`. -/
theorem exists_ctmcJumpTime_le_lt_of_tendsto {i : ι} {ω : ℕ → (ι → ι) × ℝ}
    (hω : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) (t : ℝ≥0) :
    ∃ n, ctmcJumpTime Q i ω n ≤ t ∧ (t : ℝ≥0∞) < ctmcJumpTime Q i ω (n + 1) := by
  simpa only [not_lt] using Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (t : ℝ≥0∞) < ctmcJumpTime Q i ω n) (by simp [ctmcJumpTime])
    (hω.eventually (lt_mem_nhds ENNReal.coe_lt_top)).exists

-- When the jump times tend to infinity, the path is càdlàg: it is constant on every interval
-- `[T n, T (n + 1))`, each time starts such an interval to its right, and each positive time
-- ends a nonempty interval `[T k, t)` on which the path is constant.
theorem isCadlag_ctmcPath_of_tendsto [TopologicalSpace ι] {i : ι} {ω : ℕ → (ι → ι) × ℝ}
    (hω : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) : IsCadlag (ctmcPath Q i ω) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨n, h₁, h₂⟩ := exists_ctmcJumpTime_le_lt_of_tendsto hω t
    obtain ⟨b, htb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h₂
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT (show t < b by exact_mod_cast htb)] with s hs
    rw [ctmcPath_eq_of_mem i ω (h₁.trans (by exact_mod_cast hs.1.le))
        (lt_trans (by exact_mod_cast hs.2) hb), ctmcPath_eq_of_mem i ω h₁ h₂]
  · rcases eq_or_ne t 0 with rfl | ht
    · refine ⟨i, ?_⟩
      have : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
      rw [this]
      exact tendsto_bot
    · classical
      have h : ∃ n, (t : ℝ≥0∞) ≤ ctmcJumpTime Q i ω n := by
        obtain ⟨n, -, hn⟩ := exists_ctmcJumpTime_le_lt_of_tendsto hω t
        exact ⟨n + 1, hn.le⟩
      obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        have := Nat.find_spec h
        rw [h0] at this
        exact ht (by simpa [ctmcJumpTime] using this)
      have hlt : ctmcJumpTime Q i ω k < t := not_le.1 (Nat.find_min h (by omega))
      have hle : (t : ℝ≥0∞) ≤ ctmcJumpTime Q i ω (k + 1) := hk ▸ Nat.find_spec h
      have hfin : ctmcJumpTime Q i ω k ≠ ∞ := ne_top_of_lt hlt
      have hlt' : (ctmcJumpTime Q i ω k).toNNReal < t := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin]
        exact hlt
      refine ⟨ctmcJumpChain i ω k, tendsto_nhds_of_eventually_eq ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hlt'] with s hs
      refine ctmcPath_eq_of_mem i ω ?_ (lt_of_lt_of_le (by exact_mod_cast hs.2) hle)
      rw [← ENNReal.coe_toNNReal hfin]
      exact_mod_cast hs.1.le

/-- On a finite state space with the discrete measurable structure, the step sequences whose jump
times tend to infinity form a measurable set. This is a corollary of `measurableSet_tendsto`,
applied to the measurable jump times (`ProbabilityTheory.measurable_ctmcJumpTime`). -/
theorem measurableSet_tendsto_ctmcJumpTime [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (i : ι) :
    MeasurableSet {ω : ℕ → (ι → ι) × ℝ | Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)} := by
  exact measurableSet_tendsto (l := atTop) (𝓝 ∞) (fun n => measurable_ctmcJumpTime (Q := Q) i n)

-- Almost every path of the chain is càdlàg.
theorem IsRateMatrix.ae_isCadlag_ctmcPath [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [TopologicalSpace ι] (hQ : IsRateMatrix Q) (i : ι) :
    ∀ᵐ ω ∂ctmcInputMeasure hQ, IsCadlag (ctmcPath Q i ω) :=
  (hQ.ae_tendsto_ctmcJumpTime i).mono fun _ hω => isCadlag_ctmcPath_of_tendsto hω

end ProbabilityTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tsodyks–Markram short-term synaptic plasticity

For baseline utilization `U ∈ (0, 1]`, depression recovery time `τD > 0`, facilitation
decay time `τF > 0`, absolute efficacy `A > 0` and a positive strictly increasing unbounded
spike train, this module constructs the resting Tsodyks–Markram trajectory: exponential
relaxation of available resources and release utilization between spikes, with ordered
utilization-then-resource jumps at each spike. It proves invariance of `[0, 1] × [0, 1]`,
the first-spike values `(1 - U, U)` with amplitude `A * U`, and the purely depressing
limit (`τF → 0⁺`) in which pre-spike utilization vanishes and post-spike utilization
tends to `U`.

## Reference

* M. V. Tsodyks and H. Markram, "The neural code between neocortical pyramidal neurons
  depends on neurotransmitter release probability", Proceedings of the National Academy
  of Sciences 94(2) (1997), 719–723, https://doi.org/10.1073/pnas.94.2.719;
* M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic synapses",
  Neural Computation 10(4) (1998), 821–835, Eq. (2.2),
  https://doi.org/10.1162/089976698300017502.
-/

@[expose] public section

namespace WantedExt.Biology.TsodyksMarkramWanted

open Filter
open scoped Topology

/-- A Tsodyks–Markram trajectory `(x, u)` with baseline utilization `U`, depression
recovery time `τD` and facilitation decay time `τF`, driven by the spike times
`spike k`, starting at rest: `x 0 = 1` and `u 0 = 0`. Both `x` and `u` are
right-continuous at every time `t ≥ 0`. At every time `t > 0` that is not a spike
time, `x` has derivative `(1 - x t) / τD` and `u` has derivative `-u t / τF`. At
each spike `spike k`, `x` and `u` have left limits `xMinus k` and `uMinus k` and
take the post-spike values `u (spike k) = uMinus k + U * (1 - uMinus k)` and
`x (spike k) = (1 - u (spike k)) * xMinus k`: utilization is updated before
resources are depleted. -/
def IsRestingSynapticState (U τD τF : ℝ) (spike : ℕ → ℝ)
    (x u : ℝ → ℝ) (xMinus uMinus : ℕ → ℝ) : Prop :=
  x 0 = 1 ∧ u 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt x (Set.Ici t) t ∧ ContinuousWithinAt u (Set.Ici t) t) ∧
    (∀ t : ℝ, 0 < t → t ∉ Set.range spike →
      HasDerivAt x ((1 - x t) / τD) t ∧ HasDerivAt u (-u t / τF) t) ∧
    ∀ k : ℕ,
      Tendsto x (𝓝[<] (spike k)) (𝓝 (xMinus k)) ∧
      Tendsto u (𝓝[<] (spike k)) (𝓝 (uMinus k)) ∧
      u (spike k) = uMinus k + U * (1 - uMinus k) ∧
      x (spike k) = xMinus k - u (spike k) * xMinus k ∧
      x (spike k) = (1 - u (spike k)) * xMinus k

/-- Response amplitude: post-spike utilization times pre-spike resources,
scaled by the absolute synaptic efficacy. -/
noncomputable def responseAmplitude (A : ℝ) (spike : ℕ → ℝ)
    (u : ℝ → ℝ) (xMinus : ℕ → ℝ) (k : ℕ) : ℝ :=
  A * u (spike k) * xMinus k

/-- Every time is below some spike time, since the spike train is unbounded. -/
private theorem exists_le_spike (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) : ∃ k, t ≤ spike k :=
  (h_unb.eventually (eventually_ge_atTop t)).exists

open scoped Classical in
/-- Index of the first spike at or after time `t`. -/
private noncomputable def seg (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) : ℕ :=
  Nat.find (exists_le_spike spike h_unb t)

/-- Pre-spike utilization: `0` before the first spike, then post-spike utilization
decayed by `exp (-(spike (k+1) - spike k) / τF)` across each interspike interval. -/
private noncomputable def preU (U τF : ℝ) (spike : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      (preU U τF spike k + U * (1 - preU U τF spike k)) *
        Real.exp (-(spike (k + 1) - spike k) / τF)

/-- Post-spike utilization: the jump `u⁺ = u⁻ + U * (1 - u⁻)`. -/
private noncomputable def postU (U τF : ℝ) (spike : ℕ → ℝ) (k : ℕ) : ℝ :=
  preU U τF spike k + U * (1 - preU U τF spike k)

/-- Pre-spike resources: `1` before the first spike, then recovery toward `1` across
each interspike interval. -/
private noncomputable def preX (U τD τF : ℝ) (spike : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      1 - (1 - (1 - postU U τF spike k) * preX U τD τF spike k) *
        Real.exp (-(spike (k + 1) - spike k) / τD)

/-- Post-spike resources: depletion by the updated utilization. -/
private noncomputable def postX (U τD τF : ℝ) (spike : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - postU U τF spike k) * preX U τD τF spike k

/-- Pre-spike utilization before the first spike is `0`. -/
private theorem preU_zero (U τF : ℝ) (spike : ℕ → ℝ) :
    preU U τF spike 0 = 0 := by
  simp only [preU]

/-- Pre-spike utilization after a spike is decayed post-spike utilization. -/
private theorem preU_succ (U τF : ℝ) (spike : ℕ → ℝ) (k : ℕ) :
    preU U τF spike (k + 1)
      = postU U τF spike k * Real.exp (-(spike (k + 1) - spike k) / τF) := by
  simp only [preU, postU]

/-- Pre-spike resources before the first spike are `1`. -/
private theorem preX_zero (U τD τF : ℝ) (spike : ℕ → ℝ) :
    preX U τD τF spike 0 = 1 := by
  simp only [preX]

/-- Pre-spike resources after a spike recover toward `1`. -/
private theorem preX_succ (U τD τF : ℝ) (spike : ℕ → ℝ) (k : ℕ) :
    preX U τD τF spike (k + 1)
      = 1 - (1 - postX U τD τF spike k) *
        Real.exp (-(spike (k + 1) - spike k) / τD) := by
  simp only [preX, postX]

/-- The first spike at or after `t` is at or after `t`. -/
private theorem le_seg (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) : t ≤ spike (seg spike h_unb t) := by
  classical
  exact Nat.find_spec (exists_le_spike spike h_unb t)

/-- Spikes before the first spike at or after `t` are strictly before `t`. -/
private theorem lt_of_lt_seg (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) (k : ℕ)
    (h : k < seg spike h_unb t) : spike k < t := by
  classical
  exact not_le.mp (Nat.find_min (exists_le_spike spike h_unb t) h)

/-- Before the first spike, the first spike at or after `t` is spike `0`. -/
private theorem seg_eq_zero (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) (h : t < spike 0) :
    seg spike h_unb t = 0 := by
  classical
  exact le_zero_iff.mp (Nat.find_min' (exists_le_spike spike h_unb t) h.le)

/-- At a spike time, the first spike at or after it is that spike. -/
private theorem seg_spike (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (j : ℕ) :
    seg spike h_unb (spike j) = j := by
  classical
  apply le_antisymm (Nat.find_min' (exists_le_spike spike h_unb (spike j)) le_rfl)
  by_contra hcon
  have hlt : seg spike h_unb (spike j) < j := lt_of_not_ge hcon
  have h1 := hmono hlt
  have h2 := le_seg spike h_unb (spike j)
  exact absurd h1 (not_lt_of_ge h2)

/-- Between consecutive spikes, the first spike at or after `t` is the later one. -/
private theorem seg_Ioo (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (k : ℕ) (t : ℝ)
    (hlo : spike k < t) (hhi : t < spike (k + 1)) : seg spike h_unb t = k + 1 := by
  classical
  apply le_antisymm (Nat.find_min' (exists_le_spike spike h_unb t) hhi.le)
  by_contra hcon
  have hlt : seg spike h_unb t < k + 1 := lt_of_not_ge hcon
  have hle : seg spike h_unb t ≤ k := Nat.le_of_lt_succ hlt
  have h1 := hmono.monotone hle
  have h2 := le_seg spike h_unb t
  have h3 := lt_of_le_of_lt h2 (lt_of_le_of_lt h1 hlo)
  exact lt_irrefl t h3

open scoped Classical in
/-- Resource trajectory: post-spike values at spikes, resting `1` before the first
spike, exponential recovery between spikes. -/
private noncomputable def trajX (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) : ℝ :=
  if t = spike (seg spike h_unb t) then postX U τD τF spike (seg spike h_unb t)
  else if seg spike h_unb t = 0 then 1
  else 1 - (1 - postX U τD τF spike (seg spike h_unb t - 1)) *
    Real.exp (-(t - spike (seg spike h_unb t - 1)) / τD)

open scoped Classical in
/-- Utilization trajectory: post-spike values at spikes, resting `0` before the first
spike, exponential decay between spikes. -/
private noncomputable def trajU (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) : ℝ :=
  if t = spike (seg spike h_unb t) then postU U τF spike (seg spike h_unb t)
  else if seg spike h_unb t = 0 then 0
  else postU U τF spike (seg spike h_unb t - 1) *
    Real.exp (-(t - spike (seg spike h_unb t - 1)) / τF)

/-- The resource trajectory takes post-spike values at spikes. -/
private theorem trajX_spike (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (j : ℕ) :
    trajX U τD τF spike h_unb (spike j) = postX U τD τF spike j := by
  classical
  have hseg : seg spike h_unb (spike j) = j := seg_spike spike h_unb hmono j
  unfold trajX
  rw [hseg]
  simp

/-- The utilization trajectory takes post-spike values at spikes. -/
private theorem trajU_spike (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (j : ℕ) :
    trajU U τF spike h_unb (spike j) = postU U τF spike j := by
  classical
  have hseg : seg spike h_unb (spike j) = j := seg_spike spike h_unb hmono j
  unfold trajU
  rw [hseg]
  simp

/-- The resource trajectory rests at `1` before the first spike. -/
private theorem trajX_initial (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) (h : t < spike 0) :
    trajX U τD τF spike h_unb t = 1 := by
  classical
  have hseg : seg spike h_unb t = 0 := seg_eq_zero spike h_unb t h
  have hne : t ≠ spike (seg spike h_unb t) := by rw [hseg]; exact ne_of_lt h
  unfold trajX
  rw [ite_eq_right hne, hseg]
  simp

/-- The utilization trajectory rests at `0` before the first spike. -/
private theorem trajU_initial (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ) (h : t < spike 0) :
    trajU U τF spike h_unb t = 0 := by
  classical
  have hseg : seg spike h_unb t = 0 := seg_eq_zero spike h_unb t h
  have hne : t ≠ spike (seg spike h_unb t) := by rw [hseg]; exact ne_of_lt h
  unfold trajU
  rw [ite_eq_right hne, hseg]
  simp

/-- The resource trajectory recovers exponentially between spikes. -/
private theorem trajX_Ioo (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (k : ℕ) (t : ℝ)
    (hlo : spike k < t) (hhi : t < spike (k + 1)) :
    trajX U τD τF spike h_unb t
      = 1 - (1 - postX U τD τF spike k) * Real.exp (-(t - spike k) / τD) := by
  classical
  have hseg : seg spike h_unb t = k + 1 := seg_Ioo spike h_unb hmono k t hlo hhi
  have hne : t ≠ spike (seg spike h_unb t) := by rw [hseg]; exact ne_of_lt hhi
  have hne0 : seg spike h_unb t ≠ 0 := by rw [hseg]; exact Nat.succ_ne_zero k
  unfold trajX
  rw [ite_eq_right hne, ite_eq_right hne0, hseg]
  simp

/-- The utilization trajectory decays exponentially between spikes. -/
private theorem trajU_Ioo (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (k : ℕ) (t : ℝ)
    (hlo : spike k < t) (hhi : t < spike (k + 1)) :
    trajU U τF spike h_unb t
      = postU U τF spike k * Real.exp (-(t - spike k) / τF) := by
  classical
  have hseg : seg spike h_unb t = k + 1 := seg_Ioo spike h_unb hmono k t hlo hhi
  have hne : t ≠ spike (seg spike h_unb t) := by rw [hseg]; exact ne_of_lt hhi
  have hne0 : seg spike h_unb t ≠ 0 := by rw [hseg]; exact Nat.succ_ne_zero k
  unfold trajU
  rw [ite_eq_right hne, ite_eq_right hne0, hseg]
  simp

/-- The decay factor across a nonnegative gap lies in `(0, 1]`. -/
private theorem exp_neg_div_bounds (gap τ : ℝ) (hgap : 0 ≤ gap) (hτ : 0 < τ) :
    0 < Real.exp (-gap / τ) ∧ Real.exp (-gap / τ) ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgap) hτ.le

/-- The utilization jump preserves `[0, 1]`. -/
private theorem jumpU_mem (U u : ℝ) (hU_pos : 0 < U) (hU_le : U ≤ 1)
    (hu : u ∈ Set.Icc 0 1) : u + U * (1 - u) ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc] at hu ⊢
  obtain ⟨hu0, hu1⟩ := hu
  refine ⟨add_nonneg hu0 (mul_nonneg hU_pos.le (sub_nonneg.mpr hu1)), ?_⟩
  have h2 := mul_le_mul_of_nonneg_right hU_le (sub_nonneg.mpr hu1)
  rw [one_mul] at h2
  linarith

/-- Pre-spike utilization stays in `[0, 1]`. -/
private theorem preU_mem_Icc (U τF : ℝ) (spike : ℕ → ℝ)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτF : 0 < τF)
    (hmono : StrictMono spike) (k : ℕ) : preU U τF spike k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => rw [preU_zero, Set.mem_Icc]; exact ⟨le_rfl, zero_le_one⟩
  | succ k ih =>
      rw [preU_succ]
      have hgap : 0 ≤ spike (k + 1) - spike k :=
        (sub_pos.mpr (hmono (lt_add_one k))).le
      have hexp := exp_neg_div_bounds (spike (k + 1) - spike k) τF hgap hτF
      have hpost : postU U τF spike k ∈ Set.Icc 0 1 := by
        unfold postU
        exact jumpU_mem U _ hU_pos hU_le ih
      have hexp_mem : Real.exp (-(spike (k + 1) - spike k) / τF) ∈ Set.Icc 0 1 :=
        ⟨hexp.1.le, hexp.2⟩
      exact unitInterval.mul_mem hpost hexp_mem

/-- Post-spike utilization stays in `[0, 1]`. -/
private theorem postU_mem (U τF : ℝ) (spike : ℕ → ℝ)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτF : 0 < τF)
    (hmono : StrictMono spike) (k : ℕ) : postU U τF spike k ∈ Set.Icc 0 1 := by
  unfold postU
  exact jumpU_mem U _ hU_pos hU_le
    (preU_mem_Icc U τF spike hU_pos hU_le hτF hmono k)

/-- Pre-spike resources stay in `[0, 1]`. -/
private theorem preX_mem_Icc (U τD τF : ℝ) (spike : ℕ → ℝ)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτD : 0 < τD) (hτF : 0 < τF)
    (hmono : StrictMono spike) (k : ℕ) : preX U τD τF spike k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => rw [preX_zero, Set.mem_Icc]; exact ⟨zero_le_one, le_rfl⟩
  | succ k ih =>
      rw [preX_succ]
      have hgap : 0 ≤ spike (k + 1) - spike k :=
        (sub_pos.mpr (hmono (lt_add_one k))).le
      have hexp := exp_neg_div_bounds (spike (k + 1) - spike k) τD hgap hτD
      have hpostU := postU_mem U τF spike hU_pos hU_le hτF hmono k
      have hpostX : postX U τD τF spike k ∈ Set.Icc 0 1 := by
        unfold postX
        exact unitInterval.mul_mem (Set.Icc.mem_iff_one_sub_mem.mp hpostU) ih
      have hexp_mem : Real.exp (-(spike (k + 1) - spike k) / τD) ∈ Set.Icc 0 1 :=
        ⟨hexp.1.le, hexp.2⟩
      exact Set.Icc.mem_iff_one_sub_mem.mp
        (unitInterval.mul_mem (Set.Icc.mem_iff_one_sub_mem.mp hpostX) hexp_mem)

/-- Post-spike resources stay in `[0, 1]`. -/
private theorem postX_mem (U τD τF : ℝ) (spike : ℕ → ℝ)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτD : 0 < τD) (hτF : 0 < τF)
    (hmono : StrictMono spike) (k : ℕ) : postX U τD τF spike k ∈ Set.Icc 0 1 := by
  unfold postX
  exact unitInterval.mul_mem
    (Set.Icc.mem_iff_one_sub_mem.mp (postU_mem U τF spike hU_pos hU_le hτF hmono k))
    (preX_mem_Icc U τD τF spike hU_pos hU_le hτD hτF hmono k)

/-- A time that is not a spike time and lies in a non-first segment is strictly
between two consecutive spikes. -/
private theorem seg_interior (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (t : ℝ)
    (hne : t ≠ spike (seg spike h_unb t)) (h0 : seg spike h_unb t ≠ 0) :
    ∃ m, seg spike h_unb t = m + 1 ∧ spike m < t ∧ t < spike (m + 1) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hm1 : seg spike h_unb t = m + 1 := by
    simpa [Nat.succ_eq_add_one] using hm
  refine ⟨m, hm1, lt_of_lt_seg spike h_unb t m ?_, ?_⟩
  · rw [hm1]; exact lt_add_one m
  · have hle : t ≤ spike (seg spike h_unb t) := le_seg spike h_unb t
    rw [hm1] at hle
    exact lt_of_le_of_ne hle (fun heq => hne (by rw [hm1]; exact heq))

/-- The resource trajectory stays in `[0, 1]` at every time. -/
private theorem trajX_mem (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτD : 0 < τD) (hτF : 0 < τF) (t : ℝ) :
    trajX U τD τF spike h_unb t ∈ Set.Icc 0 1 := by
  classical
  by_cases hspike : t = spike (seg spike h_unb t)
  · unfold trajX
    rw [ite_eq_left hspike]
    exact postX_mem U τD τF spike hU_pos hU_le hτD hτF hmono _
  · by_cases h0 : seg spike h_unb t = 0
    · unfold trajX
      rw [ite_eq_right hspike, ite_eq_left h0]
      exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨m, _, hlo, hhi⟩ := seg_interior spike h_unb t hspike h0
      have hval := trajX_Ioo U τD τF spike h_unb hmono m t hlo hhi
      rw [hval]
      have hgap : 0 ≤ t - spike m := (sub_pos.mpr hlo).le
      have hexp := exp_neg_div_bounds (t - spike m) τD hgap hτD
      have hexp_mem : Real.exp (-(t - spike m) / τD) ∈ Set.Icc 0 1 :=
        ⟨hexp.1.le, hexp.2⟩
      exact Set.Icc.mem_iff_one_sub_mem.mp
        (unitInterval.mul_mem
          (Set.Icc.mem_iff_one_sub_mem.mp
            (postX_mem U τD τF spike hU_pos hU_le hτD hτF hmono m)) hexp_mem)

/-- The utilization trajectory stays in `[0, 1]` at every time. -/
private theorem trajU_mem (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτF : 0 < τF) (t : ℝ) :
    trajU U τF spike h_unb t ∈ Set.Icc 0 1 := by
  classical
  by_cases hspike : t = spike (seg spike h_unb t)
  · unfold trajU
    rw [ite_eq_left hspike]
    exact postU_mem U τF spike hU_pos hU_le hτF hmono _
  · by_cases h0 : seg spike h_unb t = 0
    · unfold trajU
      rw [ite_eq_right hspike, ite_eq_left h0]
      exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨m, _, hlo, hhi⟩ := seg_interior spike h_unb t hspike h0
      have hval := trajU_Ioo U τF spike h_unb hmono m t hlo hhi
      rw [hval]
      have hgap : 0 ≤ t - spike m := (sub_pos.mpr hlo).le
      have hexp := exp_neg_div_bounds (t - spike m) τF hgap hτF
      have hexp_mem : Real.exp (-(t - spike m) / τF) ∈ Set.Icc 0 1 :=
        ⟨hexp.1.le, hexp.2⟩
      exact unitInterval.mul_mem (postU_mem U τF spike hU_pos hU_le hτF hmono m)
        hexp_mem

/-- Derivative of the resource recovery curve. -/
private theorem hasDerivAt_recovery (c a τD t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - c * Real.exp (-(s - a) / τD))
      ((1 - (1 - c * Real.exp (-(t - a) / τD))) / τD) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have hdiv : HasDerivAt (fun s : ℝ => -(s - a) / τD) (-1 / τD) t := by
    simpa only [Pi.neg_apply] using hsub.neg.div_const τD
  have hder : HasDerivAt (fun s : ℝ => 1 - c * Real.exp (-(s - a) / τD))
      (-(c * (Real.exp (-(t - a) / τD) * (-1 / τD)))) t :=
    (hdiv.exp.const_mul c).const_sub 1
  have hval : (-(c * (Real.exp (-(t - a) / τD) * (-1 / τD)))) =
      (1 - (1 - c * Real.exp (-(t - a) / τD))) / τD := by ring
  simpa only [hval] using hder

/-- Derivative of the utilization decay curve. -/
private theorem hasDerivAt_decay (c a τF t : ℝ) :
    HasDerivAt (fun s : ℝ => c * Real.exp (-(s - a) / τF))
      ((-(c * Real.exp (-(t - a) / τF))) / τF) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have hdiv : HasDerivAt (fun s : ℝ => -(s - a) / τF) (-1 / τF) t := by
    simpa only [Pi.neg_apply] using hsub.neg.div_const τF
  have hder : HasDerivAt (fun s : ℝ => c * Real.exp (-(s - a) / τF))
      (c * (Real.exp (-(t - a) / τF) * (-1 / τF))) t :=
    hdiv.exp.const_mul c
  have hval : (c * (Real.exp (-(t - a) / τF) * (-1 / τF))) =
      ((-(c * Real.exp (-(t - a) / τF))) / τF) := by ring
  simpa only [hval] using hder

/-- The resource trajectory satisfies its relaxation ODE away from spikes. -/
private theorem hasDerivAt_trajX (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike)
    (t : ℝ) (htpos : 0 < t) (htspike : t ∉ Set.range spike) :
    HasDerivAt (trajX U τD τF spike h_unb)
      ((1 - trajX U τD τF spike h_unb t) / τD) t := by
  classical
  have hle : t ≤ spike (seg spike h_unb t) := le_seg spike h_unb t
  have hne : t ≠ spike (seg spike h_unb t) := fun heq => htspike ⟨_, heq.symm⟩
  have hlt : t < spike (seg spike h_unb t) := lt_of_le_of_ne hle hne
  by_cases h0 : seg spike h_unb t = 0
  · have ht0 : t < spike 0 := by simpa [h0] using hlt
    have ht : trajX U τD τF spike h_unb t = 1 :=
      trajX_initial U τD τF spike h_unb t ht0
    have heq : trajX U τD τF spike h_unb =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds htpos ht0] with s hs
      exact trajX_initial U τD τF spike h_unb s hs.2
    have hder := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
    simpa only [ht, sub_self, zero_div] using hder
  · obtain ⟨m, _, hlo, hhi⟩ := seg_interior spike h_unb t hne h0
    have ht : trajX U τD τF spike h_unb t
        = 1 - (1 - postX U τD τF spike m) * Real.exp (-(t - spike m) / τD) :=
      trajX_Ioo U τD τF spike h_unb hmono m t hlo hhi
    have hder := hasDerivAt_recovery (1 - postX U τD τF spike m) (spike m) τD t
    have heq : trajX U τD τF spike h_unb =ᶠ[𝓝 t]
        (fun s : ℝ => 1 - (1 - postX U τD τF spike m) *
          Real.exp (-(s - spike m) / τD)) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
      exact trajX_Ioo U τD τF spike h_unb hmono m s hs.1 hs.2
    have hder2 := hder.congr_of_eventuallyEq heq
    simpa only [ht] using hder2

/-- The utilization trajectory satisfies its relaxation ODE away from spikes. -/
private theorem hasDerivAt_trajU (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike)
    (t : ℝ) (htpos : 0 < t) (htspike : t ∉ Set.range spike) :
    HasDerivAt (trajU U τF spike h_unb)
      ((-trajU U τF spike h_unb t) / τF) t := by
  classical
  have hle : t ≤ spike (seg spike h_unb t) := le_seg spike h_unb t
  have hne : t ≠ spike (seg spike h_unb t) := fun heq => htspike ⟨_, heq.symm⟩
  have hlt : t < spike (seg spike h_unb t) := lt_of_le_of_ne hle hne
  by_cases h0 : seg spike h_unb t = 0
  · have ht0 : t < spike 0 := by simpa [h0] using hlt
    have ht : trajU U τF spike h_unb t = 0 :=
      trajU_initial U τF spike h_unb t ht0
    have heq : trajU U τF spike h_unb =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds htpos ht0] with s hs
      exact trajU_initial U τF spike h_unb s hs.2
    have hder := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    simpa only [ht, neg_zero, zero_div] using hder
  · obtain ⟨m, _, hlo, hhi⟩ := seg_interior spike h_unb t hne h0
    have ht : trajU U τF spike h_unb t
        = postU U τF spike m * Real.exp (-(t - spike m) / τF) :=
      trajU_Ioo U τF spike h_unb hmono m t hlo hhi
    have hder := hasDerivAt_decay (postU U τF spike m) (spike m) τF t
    have heq : trajU U τF spike h_unb =ᶠ[𝓝 t]
        (fun s : ℝ => postU U τF spike m * Real.exp (-(s - spike m) / τF)) := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
      exact trajU_Ioo U τF spike h_unb hmono m s hs.1 hs.2
    have hder2 := hder.congr_of_eventuallyEq heq
    simpa only [ht] using hder2

/-- Continuity of the resource recovery curve. -/
private theorem continuous_recovery (c a τD : ℝ) :
    Continuous (fun s : ℝ => 1 - c * Real.exp (-(s - a) / τD)) := by
  have hsub : Continuous fun s : ℝ => s - a := continuous_id.sub continuous_const
  have hdiv : Continuous fun s : ℝ => -(s - a) / τD := hsub.neg.div_const τD
  exact continuous_const.sub (hdiv.rexp.const_mul c)

/-- Continuity of the utilization decay curve. -/
private theorem continuous_decay (c a τF : ℝ) :
    Continuous (fun s : ℝ => c * Real.exp (-(s - a) / τF)) := by
  have hsub : Continuous fun s : ℝ => s - a := continuous_id.sub continuous_const
  have hdiv : Continuous fun s : ℝ => -(s - a) / τF := hsub.neg.div_const τF
  exact hdiv.rexp.const_mul c

/-- The resource trajectory is right-continuous at every nonnegative time. -/
private theorem contWithinAt_trajX (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike)
    (hspike0 : 0 < spike 0) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (trajX U τD τF spike h_unb) (Set.Ici t) t := by
  classical
  by_cases hmem : t ∈ Set.range spike
  · obtain ⟨j, rfl⟩ := hmem
    have hja : spike j < spike (j + 1) := hmono (lt_add_one j)
    have hval : trajX U τD τF spike h_unb (spike j) = postX U τD τF spike j :=
      trajX_spike U τD τF spike h_unb hmono j
    have hcont := continuous_recovery (1 - postX U τD τF spike j) (spike j) τD
    have hbase : Tendsto (fun s : ℝ => 1 - (1 - postX U τD τF spike j) *
        Real.exp (-(s - spike j) / τD)) (𝓝[Set.Ici (spike j)] (spike j))
        (𝓝 (1 - (1 - postX U τD τF spike j) *
          Real.exp (-(spike j - spike j) / τD))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfa : (1 - (1 - postX U τD τF spike j) *
        Real.exp (-(spike j - spike j) / τD)) =
        trajX U τD τF spike h_unb (spike j) := by
      rw [hval]; simp
    have hlim : Tendsto (fun s : ℝ => 1 - (1 - postX U τD τF spike j) *
        Real.exp (-(s - spike j) / τD)) (𝓝[Set.Ici (spike j)] (spike j))
        (𝓝 (trajX U τD τF spike h_unb (spike j))) := by
      simpa only [hfa] using hbase
    have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ici (spike j)] (spike j), s < spike (j + 1) :=
      (eventually_lt_nhds hja).filter_mono nhdsWithin_le_nhds
    have heq : (fun s : ℝ => 1 - (1 - postX U τD τF spike j) *
        Real.exp (-(s - spike j) / τD)) =ᶠ[𝓝[Set.Ici (spike j)] (spike j)]
        trajX U τD τF spike h_unb := by
      filter_upwards [hev, self_mem_nhdsWithin] with s hs_lt hs_mem
      by_cases hs_eq : s = spike j
      · subst hs_eq
        rw [hval]
        simp
      · have hlo : spike j < s := lt_of_le_of_ne hs_mem (Ne.symm hs_eq)
        exact (trajX_Ioo U τD τF spike h_unb hmono j s hlo hs_lt).symm
    exact hlim.congr' heq
  · by_cases ht0 : t = 0
    · subst ht0
      have h1 : trajX U τD τF spike h_unb 0 = 1 :=
        trajX_initial U τD τF spike h_unb 0 hspike0
      have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ici 0] 0, s < spike 0 :=
        (eventually_lt_nhds hspike0).filter_mono nhdsWithin_le_nhds
      have heq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝[Set.Ici 0] 0]
          trajX U τD τF spike h_unb := by
        filter_upwards [hev] with s hs
        exact (trajX_initial U τD τF spike h_unb s hs).symm
      have hlim : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Set.Ici 0] 0)
          (𝓝 (trajX U τD τF spike h_unb 0)) := by
        rw [h1]
        exact tendsto_const_nhds
      exact hlim.congr' heq
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact (hasDerivAt_trajX U τD τF spike h_unb hmono t htpos
        hmem).continuousAt.continuousWithinAt

/-- The utilization trajectory is right-continuous at every nonnegative time. -/
private theorem contWithinAt_trajU (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike)
    (hspike0 : 0 < spike 0) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (trajU U τF spike h_unb) (Set.Ici t) t := by
  classical
  by_cases hmem : t ∈ Set.range spike
  · obtain ⟨j, rfl⟩ := hmem
    have hja : spike j < spike (j + 1) := hmono (lt_add_one j)
    have hval : trajU U τF spike h_unb (spike j) = postU U τF spike j :=
      trajU_spike U τF spike h_unb hmono j
    have hcont := continuous_decay (postU U τF spike j) (spike j) τF
    have hbase : Tendsto (fun s : ℝ => postU U τF spike j *
        Real.exp (-(s - spike j) / τF)) (𝓝[Set.Ici (spike j)] (spike j))
        (𝓝 (postU U τF spike j * Real.exp (-(spike j - spike j) / τF))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfa : (postU U τF spike j * Real.exp (-(spike j - spike j) / τF)) =
        trajU U τF spike h_unb (spike j) := by
      rw [hval]; simp
    have hlim : Tendsto (fun s : ℝ => postU U τF spike j *
        Real.exp (-(s - spike j) / τF)) (𝓝[Set.Ici (spike j)] (spike j))
        (𝓝 (trajU U τF spike h_unb (spike j))) := by
      simpa only [hfa] using hbase
    have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ici (spike j)] (spike j), s < spike (j + 1) :=
      (eventually_lt_nhds hja).filter_mono nhdsWithin_le_nhds
    have heq : (fun s : ℝ => postU U τF spike j *
        Real.exp (-(s - spike j) / τF)) =ᶠ[𝓝[Set.Ici (spike j)] (spike j)]
        trajU U τF spike h_unb := by
      filter_upwards [hev, self_mem_nhdsWithin] with s hs_lt hs_mem
      by_cases hs_eq : s = spike j
      · subst hs_eq
        rw [hval]
        simp
      · have hlo : spike j < s := lt_of_le_of_ne hs_mem (Ne.symm hs_eq)
        exact (trajU_Ioo U τF spike h_unb hmono j s hlo hs_lt).symm
    exact hlim.congr' heq
  · by_cases ht0 : t = 0
    · subst ht0
      have h1 : trajU U τF spike h_unb 0 = 0 :=
        trajU_initial U τF spike h_unb 0 hspike0
      have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ici 0] 0, s < spike 0 :=
        (eventually_lt_nhds hspike0).filter_mono nhdsWithin_le_nhds
      have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[Set.Ici 0] 0]
          trajU U τF spike h_unb := by
        filter_upwards [hev] with s hs
        exact (trajU_initial U τF spike h_unb s hs).symm
      have hlim : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Set.Ici 0] 0)
          (𝓝 (trajU U τF spike h_unb 0)) := by
        rw [h1]
        exact tendsto_const_nhds
      exact hlim.congr' heq
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact (hasDerivAt_trajU U τF spike h_unb hmono t htpos
        hmem).continuousAt.continuousWithinAt

/-- The resource trajectory has the pre-spike left limit at each spike. -/
private theorem leftLim_trajX (U τD τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (j : ℕ) :
    Tendsto (trajX U τD τF spike h_unb) (𝓝[<] (spike j))
      (𝓝 (preX U τD τF spike j)) := by
  classical
  cases j with
  | zero =>
      have h0 : preX U τD τF spike 0 = 1 := preX_zero U τD τF spike
      rw [h0]
      have heq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝[<] (spike 0)]
          trajX U τD τF spike h_unb := by
        filter_upwards [self_mem_nhdsWithin] with s hs_mem
        exact (trajX_initial U τD τF spike h_unb s hs_mem).symm
      exact tendsto_const_nhds.congr' heq
  | succ m =>
      have hmlt : spike m < spike (m + 1) := hmono (lt_add_one m)
      have hcont := continuous_recovery (1 - postX U τD τF spike m) (spike m) τD
      have hbase : Tendsto (fun s : ℝ => 1 - (1 - postX U τD τF spike m) *
          Real.exp (-(s - spike m) / τD)) (𝓝[<] (spike (m + 1)))
          (𝓝 (1 - (1 - postX U τD τF spike m) *
            Real.exp (-(spike (m + 1) - spike m) / τD))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hfb : (1 - (1 - postX U τD τF spike m) *
          Real.exp (-(spike (m + 1) - spike m) / τD)) =
          preX U τD τF spike (m + 1) := by
        rw [preX_succ]
      have hlim : Tendsto (fun s : ℝ => 1 - (1 - postX U τD τF spike m) *
          Real.exp (-(s - spike m) / τD)) (𝓝[<] (spike (m + 1)))
          (𝓝 (preX U τD τF spike (m + 1))) := by
        simpa only [hfb] using hbase
      have hev : ∀ᶠ s : ℝ in 𝓝[<] (spike (m + 1)), spike m < s :=
        (eventually_gt_nhds hmlt).filter_mono nhdsWithin_le_nhds
      have heq : (fun s : ℝ => 1 - (1 - postX U τD τF spike m) *
          Real.exp (-(s - spike m) / τD)) =ᶠ[𝓝[<] (spike (m + 1))]
          trajX U τD τF spike h_unb := by
        filter_upwards [hev, self_mem_nhdsWithin] with s hs_lo hs_hi
        exact (trajX_Ioo U τD τF spike h_unb hmono m s hs_lo hs_hi).symm
      exact hlim.congr' heq

/-- The utilization trajectory has the pre-spike left limit at each spike. -/
private theorem leftLim_trajU (U τF : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (j : ℕ) :
    Tendsto (trajU U τF spike h_unb) (𝓝[<] (spike j))
      (𝓝 (preU U τF spike j)) := by
  classical
  cases j with
  | zero =>
      have h0 : preU U τF spike 0 = 0 := preU_zero U τF spike
      rw [h0]
      have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[<] (spike 0)]
          trajU U τF spike h_unb := by
        filter_upwards [self_mem_nhdsWithin] with s hs_mem
        exact (trajU_initial U τF spike h_unb s hs_mem).symm
      exact tendsto_const_nhds.congr' heq
  | succ m =>
      have hmlt : spike m < spike (m + 1) := hmono (lt_add_one m)
      have hcont := continuous_decay (postU U τF spike m) (spike m) τF
      have hbase : Tendsto (fun s : ℝ => postU U τF spike m *
          Real.exp (-(s - spike m) / τF)) (𝓝[<] (spike (m + 1)))
          (𝓝 (postU U τF spike m * Real.exp (-(spike (m + 1) - spike m) / τF))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hfb : (postU U τF spike m * Real.exp (-(spike (m + 1) - spike m) / τF)) =
          preU U τF spike (m + 1) := by
        rw [preU_succ]
      have hlim : Tendsto (fun s : ℝ => postU U τF spike m *
          Real.exp (-(s - spike m) / τF)) (𝓝[<] (spike (m + 1)))
          (𝓝 (preU U τF spike (m + 1))) := by
        simpa only [hfb] using hbase
      have hev : ∀ᶠ s : ℝ in 𝓝[<] (spike (m + 1)), spike m < s :=
        (eventually_gt_nhds hmlt).filter_mono nhdsWithin_le_nhds
      have heq : (fun s : ℝ => postU U τF spike m *
          Real.exp (-(s - spike m) / τF)) =ᶠ[𝓝[<] (spike (m + 1))]
          trajU U τF spike h_unb := by
        filter_upwards [hev, self_mem_nhdsWithin] with s hs_lo hs_hi
        exact (trajU_Ioo U τF spike h_unb hmono m s hs_lo hs_hi).symm
      exact hlim.congr' heq

/-- The decay factor across a positive gap `Δ` vanishes as `τF` tends to zero
from above. -/
private theorem tendsto_exp_neg_div_nhdsGT (Δ : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun τF : ℝ => Real.exp (-Δ / τF)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun τF : ℝ => τF⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun τF : ℝ => Δ * τF⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop hΔ hinv
  have hneg : Tendsto (fun τF : ℝ => -(Δ * τF⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun τF : ℝ => Real.exp (-(Δ * τF⁻¹))) (𝓝[>] (0 : ℝ))
      (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hpt : ∀ τF : ℝ, Real.exp (-(Δ * τF⁻¹)) = Real.exp (-Δ / τF) := by
    intro τF
    congr 1
    ring
  have heq : (fun τF : ℝ => Real.exp (-(Δ * τF⁻¹))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun τF : ℝ => Real.exp (-Δ / τF)) :=
    Eventually.of_forall hpt
  exact hexp.congr' heq

/-- As `τF → 0⁺`, pre-spike utilization vanishes and post-spike utilization
tends to `U`, at every spike. -/
private theorem tendsto_pre_postU (U : ℝ) (spike : ℕ → ℝ)
    (hmono : StrictMono spike) (k : ℕ) :
    Tendsto (fun τF : ℝ => preU U τF spike k) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun τF : ℝ => postU U τF spike k) (𝓝[>] (0 : ℝ)) (𝓝 U) := by
  induction k with
  | zero =>
      constructor
      · have heq : (fun τF : ℝ => preU U τF spike 0) = fun _ => (0 : ℝ) := by
          funext τF
          exact preU_zero U τF spike
        rw [heq]
        exact tendsto_const_nhds
      · have hU : ∀ τF : ℝ, postU U τF spike 0 = U := fun τF => by
          unfold postU
          rw [preU_zero]
          ring
        have heq : (fun τF : ℝ => postU U τF spike 0) = fun _ => U := funext hU
        rw [heq]
        exact tendsto_const_nhds
  | succ k ih =>
      obtain ⟨ih_pre, ih_post⟩ := ih
      have hΔ : 0 < spike (k + 1) - spike k := sub_pos.mpr (hmono (lt_add_one k))
      have hexp := tendsto_exp_neg_div_nhdsGT (spike (k + 1) - spike k) hΔ
      have hpre : Tendsto (fun τF : ℝ => preU U τF spike (k + 1)) (𝓝[>] (0 : ℝ))
          (𝓝 0) := by
        have heq : (fun τF : ℝ => preU U τF spike (k + 1))
            = (fun τF : ℝ => postU U τF spike k *
              Real.exp (-(spike (k + 1) - spike k) / τF)) := by
          funext τF
          exact preU_succ U τF spike k
        rw [heq]
        have hmul := ih_post.mul hexp
        simpa only [mul_zero] using hmul
      have hpost : Tendsto (fun τF : ℝ => postU U τF spike (k + 1)) (𝓝[>] (0 : ℝ))
          (𝓝 U) := by
        have heq : (fun τF : ℝ => postU U τF spike (k + 1))
            = (fun τF : ℝ => preU U τF spike (k + 1) +
              U * (1 - preU U τF spike (k + 1))) := by
          funext τF
          exact rfl
        rw [heq]
        have hsub : Tendsto (fun τF : ℝ => 1 - preU U τF spike (k + 1))
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub hpre
        have hmul2 : Tendsto (fun τF : ℝ => U * (1 - preU U τF spike (k + 1)))
            (𝓝[>] (0 : ℝ)) (𝓝 (U * (1 - 0))) :=
          hsub.const_mul U
        have hadd : Tendsto (fun τF : ℝ => preU U τF spike (k + 1) +
            U * (1 - preU U τF spike (k + 1))) (𝓝[>] (0 : ℝ))
            (𝓝 (0 + U * (1 - 0))) :=
          hpre.add hmul2
        simpa only [sub_zero, mul_one, zero_add] using hadd
      exact ⟨hpre, hpost⟩

/-- Post-spike utilization at each spike tends to `U` as `τF → 0⁺`. -/
private theorem tendsto_trajU_spike (U : ℝ) (spike : ℕ → ℝ)
    (h_unb : Tendsto spike atTop atTop) (hmono : StrictMono spike) (k : ℕ) :
    Tendsto (fun τF : ℝ => trajU U τF spike h_unb (spike k)) (𝓝[>] (0 : ℝ))
      (𝓝 U) := by
  have heq : (fun τF : ℝ => trajU U τF spike h_unb (spike k))
      = (fun τF : ℝ => postU U τF spike k) := by
    funext τF
    exact trajU_spike U τF spike h_unb hmono k
  rw [heq]
  exact (tendsto_pre_postU U spike hmono k).2

/-- Post-spike utilization at the first spike is `U`. -/
private theorem postU_zero_eq (U τF : ℝ) (spike : ℕ → ℝ) :
    postU U τF spike 0 = U := by
  unfold postU
  simp only [preU_zero, sub_zero, mul_one, zero_add]

/-- Post-spike resources at the first spike are `1 - U`. -/
private theorem postX_zero_eq (U τD τF : ℝ) (spike : ℕ → ℝ) :
    postX U τD τF spike 0 = 1 - U := by
  unfold postX
  simp only [preX_zero, mul_one, postU_zero_eq]

/-- The constructed trajectory is resting, stays in `[0, 1]`, and has the
first-spike values and amplitude. -/
private theorem resting_traj (U τD A τF : ℝ) (spike : ℕ → ℝ)
    (hU_pos : 0 < U) (hU_le : U ≤ 1) (hτD : 0 < τD)
    (hspike_pos : 0 < spike 0) (hspike_order : StrictMono spike)
    (hspike_unbounded : Tendsto spike atTop atTop) (hτF : 0 < τF) :
    IsRestingSynapticState U τD τF spike (trajX U τD τF spike hspike_unbounded)
      (trajU U τF spike hspike_unbounded) (preX U τD τF spike)
      (preU U τF spike) ∧
    (∀ t : ℝ, 0 ≤ t →
      trajX U τD τF spike hspike_unbounded t ∈ Set.Icc 0 1 ∧
      trajU U τF spike hspike_unbounded t ∈ Set.Icc 0 1) ∧
    preX U τD τF spike 0 = 1 ∧ preU U τF spike 0 = 0 ∧
    trajU U τF spike hspike_unbounded (spike 0) = U ∧
    trajX U τD τF spike hspike_unbounded (spike 0) = 1 - U ∧
    responseAmplitude A spike (trajU U τF spike hspike_unbounded)
      (preX U τD τF spike) 0 = A * U := by
  refine ⟨?_, ?_, preX_zero U τD τF spike, preU_zero U τF spike, ?_, ?_, ?_⟩
  · unfold IsRestingSynapticState
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact trajX_initial U τD τF spike hspike_unbounded 0 hspike_pos
    · exact trajU_initial U τF spike hspike_unbounded 0 hspike_pos
    · intro t ht
      exact ⟨contWithinAt_trajX U τD τF spike hspike_unbounded hspike_order
        hspike_pos t ht,
        contWithinAt_trajU U τF spike hspike_unbounded hspike_order hspike_pos
          t ht⟩
    · intro t htpos htnspike
      exact ⟨hasDerivAt_trajX U τD τF spike hspike_unbounded hspike_order t
        htpos htnspike,
        hasDerivAt_trajU U τF spike hspike_unbounded hspike_order t htpos
          htnspike⟩
    · intro k
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact leftLim_trajX U τD τF spike hspike_unbounded hspike_order k
      · exact leftLim_trajU U τF spike hspike_unbounded hspike_order k
      · have h := trajU_spike U τF spike hspike_unbounded hspike_order k
        unfold postU at h
        exact h
      · have hx := trajX_spike U τD τF spike hspike_unbounded hspike_order k
        have hu := trajU_spike U τF spike hspike_unbounded hspike_order k
        unfold postX at hx
        rw [hx, hu]
        ring
      · have hx := trajX_spike U τD τF spike hspike_unbounded hspike_order k
        have hu := trajU_spike U τF spike hspike_unbounded hspike_order k
        unfold postX at hx
        rw [hx, hu]
  · intro t ht
    exact ⟨trajX_mem U τD τF spike hspike_unbounded hspike_order hU_pos hU_le
      hτD hτF t,
      trajU_mem U τF spike hspike_unbounded hspike_order hU_pos hU_le hτF t⟩
  · rw [trajU_spike U τF spike hspike_unbounded hspike_order 0, postU_zero_eq]
  · rw [trajX_spike U τD τF spike hspike_unbounded hspike_order 0, postX_zero_eq]
  · unfold responseAmplitude
    rw [trajU_spike U τF spike hspike_unbounded hspike_order 0, postU_zero_eq,
      preX_zero]
    ring

/-- **Tsodyks–Markram synaptic dynamics, invariance and depressing limit.**
For baseline utilization `0 < U ≤ 1`, positive depression recovery time `τD` and
absolute efficacy `A`, and a positive strictly increasing spike train, there is
for every `τF > 0` a resting synaptic trajectory satisfying the relaxation ODEs
and the ordered utilization/resource jumps in `IsRestingSynapticState`.
Both coordinates stay in `[0, 1]` at every nonnegative time. The first spike has
pre-spike state `(1, 0)`, post-spike state `(1 - U, U)`, and amplitude `A * U`.
For each fixed spike, pre-spike utilization tends to `0` and post-spike utilization
tends to `U` as `τF` tends to zero from above.

Indices are zero based: `spike 0` is the first spike. To specify a global
trajectory for all nonnegative times, the spike train is additionally assumed
nonaccumulating: its times tend to positive infinity. Strict ordering alone
allows finite accumulation and does not suffice for this global formulation.
Values at spike times are right limits, and left limits are explicit in the
state predicate. The depressing limit uses positive `τF`, not evaluation at zero.

Sources: M. V. Tsodyks and H. Markram, "The neural code between neocortical pyramidal
neurons depends on neurotransmitter release probability", Proceedings of the
National Academy of Sciences 94(2) (1997), 719–723,
https://doi.org/10.1073/pnas.94.2.719;
M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic synapses",
Neural Computation 10(4) (1998), 821–835, Eq. (2.2),
https://doi.org/10.1162/089976698300017502. -/
public theorem tsodyks_markram_synaptic_dynamics
    (U τD A : ℝ) (hU_pos : 0 < U) (hU_le : U ≤ 1)
    (hτD : 0 < τD) (hA : 0 < A)
    (spike : ℕ → ℝ) (hspike_pos : 0 < spike 0)
    (hspike_order : StrictMono spike) (hspike_unbounded : Tendsto spike atTop atTop) :
    ∃ (x u : ℝ → ℝ → ℝ) (xMinus uMinus : ℝ → ℕ → ℝ),
      (∀ τF : ℝ, 0 < τF →
        IsRestingSynapticState U τD τF spike (x τF) (u τF)
          (xMinus τF) (uMinus τF) ∧
        (∀ t : ℝ, 0 ≤ t →
          x τF t ∈ Set.Icc 0 1 ∧ u τF t ∈ Set.Icc 0 1) ∧
        xMinus τF 0 = 1 ∧ uMinus τF 0 = 0 ∧
        u τF (spike 0) = U ∧ x τF (spike 0) = 1 - U ∧
        responseAmplitude A spike (u τF) (xMinus τF) 0 = A * U) ∧
      ∀ k : ℕ,
        Tendsto (fun τF : ℝ => uMinus τF k) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        Tendsto (fun τF : ℝ => u τF (spike k)) (𝓝[>] (0 : ℝ)) (𝓝 U) := by
  -- The proof does not need `hA`; it stays in the statement, which is kept
  -- token for token, and this line keeps the unused-variable linter quiet.
  have _ := hA
  refine ⟨fun τF t => trajX U τD τF spike hspike_unbounded t,
    fun τF t => trajU U τF spike hspike_unbounded t,
    fun τF k => preX U τD τF spike k,
    fun τF k => preU U τF spike k, ?_, ?_⟩
  · intro τF hτF
    exact resting_traj U τD A τF spike hU_pos hU_le hτD hspike_pos hspike_order
      hspike_unbounded hτF
  · intro k
    exact ⟨(tendsto_pre_postU U spike hspike_order k).1,
      tendsto_trajU_spike U spike hspike_unbounded hspike_order k⟩

end WantedExt.Biology.TsodyksMarkramWanted

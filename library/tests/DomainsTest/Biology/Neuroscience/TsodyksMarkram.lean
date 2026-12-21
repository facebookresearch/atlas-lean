/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.TsodyksMarkram
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Unit spike train for Tsodyks–Markram dynamics -/

open WantedExt.Biology.TsodyksMarkramWanted Filter
open scoped Topology

namespace DomainsTest.Biology.TsodyksMarkram

/-- Unit spike train: spikes at `1, 2, …`. -/
private def unitSpike : ℕ → ℝ := fun k => (k : ℝ) + 1

/-- The first unit spike is positive. -/
private theorem unitSpike_pos : 0 < unitSpike 0 := by
  unfold unitSpike
  norm_num

/-- The unit spike train is strictly increasing. -/
private theorem unitSpike_mono : StrictMono unitSpike := by
  intro a b hab
  have h : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  unfold unitSpike
  linarith

/-- The unit spike train is unbounded. -/
private theorem unitSpike_unbounded : Tendsto unitSpike atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  unfold unitSpike
  exact h

/-- The midpoint `3 / 2` is not a spike time. -/
private theorem mid_not_spike : (3 / 2 : ℝ) ∉ Set.range unitSpike := by
  rintro ⟨k, hk⟩
  unfold unitSpike at hk
  have hk' : (k : ℝ) = 1 / 2 := by linarith
  have h1 : (k : ℝ) < 1 := by linarith
  have hk0 : k < 1 := by exact_mod_cast h1
  rw [Nat.lt_one_iff] at hk0
  subst hk0
  norm_num at hk'

/-- The theorem instantiated at `U = 1 / 2`, `τD = 1`, `A = 2`. -/
private theorem tsodyks_unit :
    ∃ (x u : ℝ → ℝ → ℝ) (xMinus uMinus : ℝ → ℕ → ℝ),
      (∀ τF : ℝ, 0 < τF →
        IsRestingSynapticState (1 / 2) 1 τF unitSpike (x τF) (u τF)
          (xMinus τF) (uMinus τF) ∧
        (∀ t : ℝ, 0 ≤ t →
          x τF t ∈ Set.Icc 0 1 ∧ u τF t ∈ Set.Icc 0 1) ∧
        xMinus τF 0 = 1 ∧ uMinus τF 0 = 0 ∧
        u τF (unitSpike 0) = 1 / 2 ∧ x τF (unitSpike 0) = 1 - 1 / 2 ∧
        responseAmplitude 2 unitSpike (u τF) (xMinus τF) 0 = 2 * (1 / 2)) ∧
      ∀ k : ℕ,
        Tendsto (fun τF : ℝ => uMinus τF k) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        Tendsto (fun τF : ℝ => u τF (unitSpike k)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) :=
  tsodyks_markram_synaptic_dynamics (1 / 2) 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) unitSpike unitSpike_pos unitSpike_mono
    unitSpike_unbounded

/-- First spike: post-spike utilization `1 / 2` and pre-spike resources `1` give
amplitude `1` at efficacy `2`. -/
private theorem first_spike_amplitude (u : ℝ → ℝ) (xMinus : ℕ → ℝ)
    (hu : u (unitSpike 0) = 1 / 2) (hx : xMinus 0 = 1) :
    responseAmplitude 2 unitSpike u xMinus 0 = 1 := by
  unfold responseAmplitude
  rw [hu, hx]
  norm_num

/-- Any resting trajectory satisfies the relaxation ODEs at the interior time
`3 / 2` with `τF = 2`. -/
private theorem ode_mid_interval (x u : ℝ → ℝ) (xMinus uMinus : ℕ → ℝ)
    (hrest : IsRestingSynapticState (1 / 2) 1 2 unitSpike x u xMinus uMinus) :
    HasDerivAt x ((1 - x (3 / 2)) / 1) (3 / 2) ∧
    HasDerivAt u (-u (3 / 2) / 2) (3 / 2) := by
  unfold IsRestingSynapticState at hrest
  obtain ⟨_, _, _, hode, _⟩ := hrest
  exact hode (3 / 2) (by norm_num) mid_not_spike

/-- The invariance conjunct gives membership in `[0, 1]` at the interior time
`3 / 2` and at the second spike. -/
private theorem invariance_points (x u : ℝ → ℝ → ℝ)
    (hmem : ∀ τF : ℝ, 0 < τF → ∀ t : ℝ, 0 ≤ t →
      x τF t ∈ Set.Icc 0 1 ∧ u τF t ∈ Set.Icc 0 1) :
    x 2 (3 / 2) ∈ Set.Icc 0 1 ∧ u 2 2 ∈ Set.Icc 0 1 := by
  exact ⟨(hmem 2 (by norm_num) (3 / 2) (by norm_num)).1,
    (hmem 2 (by norm_num) 2 (by norm_num)).2⟩

/-- Any resting trajectory takes the ordered jumps at the second spike with
`τF = 2`: utilization updates from `uMinus 1`, then resources deplete. -/
private theorem jump_second_spike (x u : ℝ → ℝ) (xMinus uMinus : ℕ → ℝ)
    (hrest : IsRestingSynapticState (1 / 2) 1 2 unitSpike x u xMinus uMinus) :
    u (unitSpike 1) = uMinus 1 + (1 / 2) * (1 - uMinus 1) ∧
    x (unitSpike 1) = (1 - u (unitSpike 1)) * xMinus 1 := by
  unfold IsRestingSynapticState at hrest
  obtain ⟨_, _, _, _, hjump⟩ := hrest
  obtain ⟨_, _, hju, _, hjx2⟩ := hjump 1
  exact ⟨hju, hjx2⟩

/-- The depressing-limit conjunct gives, at the second spike, vanishing
pre-spike utilization and post-spike utilization tending to `1 / 2`. -/
private theorem depressing_limit_second_spike (u : ℝ → ℝ → ℝ)
    (uMinus : ℝ → ℕ → ℝ)
    (hlim : ∀ k : ℕ,
      Tendsto (fun τF : ℝ => uMinus τF k) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
      Tendsto (fun τF : ℝ => u τF (unitSpike k)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2))) :
    Tendsto (fun τF : ℝ => uMinus τF 1) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun τF : ℝ => u τF (unitSpike 1)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) :=
  hlim 1

end DomainsTest.Biology.TsodyksMarkram

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.BMSSpikingNetwork
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the Beslon–Mazet–Soula network -/

open Domains.Biology.Neuroscience.BMSSpikingNetwork Filter Set Topology

namespace DomainsTest.Biology.Neuroscience.BMSSpikingNetwork

-- One neuron without synapses, threshold 1, leak 1/2 and external current 1/4.
private noncomputable def quiet : Network 1 := ⟨0, 1, 1 / 2, fun _ => 1 / 4⟩

private theorem quiet_γ_nonneg : 0 ≤ quiet.γ := by norm_num [quiet]

private theorem quiet_γ_lt_one : quiet.γ < 1 := by norm_num [quiet]

private theorem quiet_upperBound : quiet.upperBound = 1 / 2 := by
  rw [Network.upperBound_def]
  norm_num [quiet]

-- $V^{+} \le V_{\max} = 1/2 < \theta = 1$.
private theorem quiet_supPotential_lt : quiet.supPotential < quiet.θ :=
  (quiet.supPotential_le_upperBound quiet_γ_nonneg quiet_γ_lt_one).trans_lt
    (by rw [quiet_upperBound]; norm_num [quiet])

-- Neural death: $V^{+} = 1/2$, $d(\Omega, \mathcal S) = 1/2$ and $\Omega = \{1/2\}$.
example : quiet.supPotential = 1 / 2 ∧ quiet.thresholdDist = 1 / 2 ∧
    quiet.omegaSet = {fun _ => 1 / 2} := by
  obtain ⟨hs, hd, hΩ, -, -⟩ := quiet.neural_death quiet_γ_nonneg quiet_γ_lt_one
    quiet_supPotential_lt
  have hs' : quiet.supPotential = 1 / 2 := by rw [hs]; norm_num [quiet]
  refine ⟨hs', by rw [hd, hs']; norm_num [quiet], ?_⟩
  rw [hΩ]
  congr 1
  funext i
  norm_num [quiet]

-- In the neural-death case $d(\Omega, \mathcal S) > 0$, and the theorem for
-- $d(\Omega, \mathcal S) > 0$ gives a finite $\Omega$ mapped into itself.
example : 0 < quiet.thresholdDist ∧ quiet.omegaSet.Finite ∧
    MapsTo quiet.map quiet.omegaSet quiet.omegaSet := by
  obtain ⟨-, hd, -, -, -⟩ := quiet.neural_death quiet_γ_nonneg quiet_γ_lt_one
    quiet_supPotential_lt
  have hpos : 0 < quiet.thresholdDist := by rw [hd]; linarith [quiet_supPotential_lt]
  obtain ⟨hfin, hmaps, -⟩ :=
    quiet.omegaSet_finite_periodic_stable quiet_γ_nonneg quiet_γ_lt_one hpos
  exact ⟨hpos, hfin, hmaps⟩

-- The raster plot of the zero potential starts with no neuron firing.
example : quiet.raster 0 0 = fun _ => false := by
  funext i
  rw [Network.raster_apply]
  exact decide_eq_false (by norm_num [quiet])

-- One neuron without synapses, threshold 1, leak 1/2 and current θ (1 - γ) = 1/2.
private noncomputable def ghost : Network 1 := ⟨0, 1, 1 / 2, fun _ => 1 / 2⟩

-- The orbit of $\theta = 1$ is a ghost orbit, $d(\Omega, \mathcal S) = 0$ and $V^{+} \ge \theta$.
example : ghost.IsGhostOrbit (fun _ => 1) ∧ ghost.thresholdDist = 0 ∧ 1 ≤ ghost.supPotential := by
  obtain ⟨-, -, hθ, hd⟩ := Network.isGhostOrbit_of_critical_current ghost rfl (by norm_num [ghost])
    (by norm_num [ghost]) (by norm_num [ghost]) (by funext i; norm_num [ghost])
  have hγ0 : 0 ≤ ghost.γ := by norm_num [ghost]
  have hγ1 : ghost.γ < 1 := by norm_num [ghost]
  exact ⟨hθ, hd, (ghost.trichotomy hγ0 hγ1).2.2.2.2 hd⟩

-- Leak rate 0: one neuron without synapses, threshold 1 and current 1/2 has
-- $V^{+} = d(\Omega, \mathcal S) = 1/2$.
private noncomputable def memoryless : Network 1 := ⟨0, 1, 0, fun _ => 1 / 2⟩

example : memoryless.supPotential = 1 / 2 ∧ memoryless.thresholdDist = 1 / 2 := by
  have hγ0 : 0 ≤ memoryless.γ := by norm_num [memoryless]
  have hγ1 : memoryless.γ < 1 := by norm_num [memoryless]
  have hV : memoryless.supPotential < memoryless.θ :=
    (memoryless.supPotential_le_upperBound hγ0 hγ1).trans_lt
      (by rw [Network.upperBound_def]; norm_num [memoryless])
  obtain ⟨hs, hd, -, -, -⟩ := memoryless.neural_death hγ0 hγ1 hV
  have hs' : memoryless.supPotential = 1 / 2 := by rw [hs]; norm_num [memoryless]
  exact ⟨hs', by rw [hd, hs']; norm_num [memoryless]⟩

-- With leak rate 0, the current $\theta (1 - \gamma) = 1$ makes the neuron fire at time 1 from
-- rest.
example : (⟨0, 1, 0, fun _ => 1⟩ : Network 1).raster 0 1 = fun _ => true := by
  funext i
  simp [Network.raster_apply, Network.map_apply]

-- One neuron without synapses, threshold 1, leak 0 and current 2.
private noncomputable def saturated : Network 1 := ⟨0, 1, 0, fun _ => 2⟩

private theorem saturated_map (V : Fin 1 → ℝ) : saturated.map V = fun _ => 2 := by
  funext i
  rw [Network.map_apply]
  by_cases h : (1 : ℝ) ≤ V 0 <;> simp [saturated, h]

private theorem saturated_iterate_succ (V : Fin 1 → ℝ) (t : ℕ) :
    saturated.map^[t + 1] V = fun _ => 2 := by
  rw [Function.iterate_succ_apply', saturated_map]

private theorem saturated_tendsto (V : Fin 1 → ℝ) :
    Tendsto (fun t => saturated.map^[t] V) atTop (𝓝 fun _ => 2) :=
  (tendsto_add_atTop_iff_nat 1).1 (by simp only [saturated_iterate_succ]; exact tendsto_const_nhds)

private theorem saturated_zero_mem : (0 : Fin 1 → ℝ) ∈ saturated.phaseSpace :=
  saturated.mem_phaseSpace.2 fun _ => ⟨by rw [Network.lowerBound_def]; exact min_le_left _ _,
    by rw [Network.upperBound_def]; exact le_max_left _ _⟩

private theorem saturated_omegaSet : saturated.omegaSet = {fun _ => 2} := by
  have hω : ∀ V : Fin 1 → ℝ,
      omegaLimit atTop (fun t W => saturated.map^[t] W) {V} = {fun _ => 2} := by
    intro V
    refine Set.ext fun y => ?_
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
    exact ⟨fun hy => eq_of_nhds_neBot (ClusterPt.mono hy (saturated_tendsto V)).neBot,
      fun e => e ▸ (saturated_tendsto V).mapClusterPt⟩
  refine Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, -, hyx⟩ := saturated.mem_omegaSet.1 hy
    rwa [hω x] at hyx
  · exact saturated.mem_omegaSet.2 ⟨0, saturated_zero_mem, by rw [hω 0]; exact hy⟩

private theorem saturated_supPotential : saturated.supPotential = 2 := by
  have hlim : ∀ (x : Fin 1 → ℝ) (i : Fin 1),
      limsup (fun t => (saturated.map^[t] x) i) atTop = 2 := fun x i =>
    (((continuous_apply i).tendsto _).comp (saturated_tendsto x)).limsup_eq
  have himg : ∀ i : Fin 1,
      (fun V => limsup (fun t => (saturated.map^[t] V) i) atTop) '' saturated.phaseSpace =
        {2} := by
    intro i
    refine Set.ext fun a => ⟨?_, fun ha => ⟨0, saturated_zero_mem, ?_⟩⟩
    · rintro ⟨x, -, rfl⟩
      exact hlim x i
    · rw [mem_singleton_iff.1 ha]
      exact hlim 0 i
  rw [Network.supPotential_def]
  simp only [himg, csSup_singleton, ciSup_const]

private theorem saturated_thresholdDist : saturated.thresholdDist = 1 := by
  have horb : ∀ (y : saturated.omegaSet) (t : ℕ),
      saturated.map^[t] (y : Fin 1 → ℝ) = fun _ => 2 := by
    intro y t
    have hy : (y : Fin 1 → ℝ) = fun _ => 2 := by
      simpa [saturated_omegaSet] using y.2
    cases t with
    | zero => simpa using hy
    | succ t => exact saturated_iterate_succ _ t
  have : Nonempty saturated.omegaSet := ⟨⟨fun _ => 2, by rw [saturated_omegaSet]; rfl⟩⟩
  rw [Network.thresholdDist_def]
  simp only [horb, ciInf_const]
  norm_num [saturated]

-- The stable periodic regime: $d(\Omega, \mathcal S) = 1 > 0$ and $V^{+} = 2 > \theta = 1$, with
-- $\Omega = \{2\}$ finite and mapped into itself.
example : 0 < saturated.thresholdDist ∧ saturated.θ < saturated.supPotential ∧
    saturated.omegaSet.Finite ∧ MapsTo saturated.map saturated.omegaSet saturated.omegaSet := by
  have hd : 0 < saturated.thresholdDist := by rw [saturated_thresholdDist]; norm_num
  have hγ0 : 0 ≤ saturated.γ := by norm_num [saturated]
  have hγ1 : saturated.γ < 1 := by norm_num [saturated]
  obtain ⟨hfin, hmaps, -⟩ := saturated.omegaSet_finite_periodic_stable hγ0 hγ1 hd
  exact ⟨hd, by rw [saturated_supPotential]; norm_num [saturated], hfin, hmaps⟩

end DomainsTest.Biology.Neuroscience.BMSSpikingNetwork

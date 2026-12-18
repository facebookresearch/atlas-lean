/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.RefractorySpikingInvariance
import Mathlib.Tactic.FinCases

/-!
# Tests for absolutely refractory spiking dynamics

A one-neuron network with refractory duration two has spike masses `1/4` and `3/4`.
The examples check every transition, the joint masses, invariance, marginal recovery,
uniqueness, irreducibility, primitivity, and both convergence conclusions.
A coupled two-neuron network gives equal spike bits mass `3/8` and unequal bits mass `1/8`;
its conditional log-odds depend on the other neuron. The examples check its sweep invariance,
spike marginal, convergence, and an all-active joint mass.

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211.
-/

namespace DomainsTest.Biology.Neuroscience.RefractorySpikingInvariance

open WantedExt.Biology.RefractorySpikingInvarianceWanted

private noncomputable def mass (z : Fin 1 → Bool) : ℝ := if z 0 then 3 / 4 else 1 / 4

private noncomputable def potential (_ : Fin 1 → Bool) (_ : Fin 1) : ℝ := Real.log 3

private def state (s : Fin 3) : Fin 1 → Fin 3 := fun _ => s

private lemma mass_positive (z : Fin 1 → Bool) : 0 < mass z := by
  cases h : z 0 <;> norm_num [mass, h]

private lemma mass_normalized : ∑ z : Fin 1 → Bool, mass z = 1 := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp mass]
  norm_num [mass, Equiv.funUnique]

private lemma conditional_log_odds (z : Fin 1 → Bool) (k : Fin 1) :
    potential z k = Real.log
      (WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability mass z k true /
        WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
          mass z k false) := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  norm_num [potential, mass,
    WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability]

private lemma firing : Real.sigmoid (Real.log 3 - Real.log 2) = 3 / 5 := by
  rw [Real.sigmoid, neg_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

local notation "network" => target_distribution_invariant_under_refractory_spiking
  1 2 (by norm_num) mass potential mass_positive mass_normalized conditional_log_odds

example (s t : Fin 3) : singleNeuronKernel potential 2 0 (state s) (state t) =
    (if s = 0 ∨ s = 1 then
      if t = 2 then 3 / 5 else if t = 0 then 2 / 5 else 0
    else if t = 1 then 1 else 0) := by
  have he : Function.update (state t) 0 ((state s) 0) = state s := by
    funext k
    fin_cases k
    simp [state]
  rw [singleNeuronKernel, ite_eq_left he]
  fin_cases s <;> fin_cases t <;> norm_num [state, potential, firing]

private lemma joint_state (s : Fin 3) : jointDistribution mass 2 (state s) =
    if s = 0 then 1 / 4 else 3 / 8 := by
  fin_cases s <;> norm_num [jointDistribution, spikeOf, mass, state, Fin.sum_univ_succ]

example : singleNeuronKernel (fun _ _ => Real.log 3) 2 (0 : Fin 2)
    (fun _ => (0 : Fin 3)) (fun k => if k = 0 then 2 else 1) = 0 := by
  have hguard : Function.update (fun k : Fin 2 => if k = 0 then (2 : Fin 3) else 1)
      0 0 ≠ (fun _ => (0 : Fin 3)) := by
    intro h
    have he := congrFun h 1
    norm_num at he
  simp [singleNeuronKernel, hguard]

example : IsInvariantDistribution (jointDistribution mass 2) (singleNeuronKernel potential 2 0) :=
  network.1 0

example : IsIrreducible (fullKernel potential 2) := network.2.1

example : IsAperiodic (fullKernel potential 2) := network.2.2.1

example : IsInvariantDistribution (jointDistribution mass 2) (fullKernel potential 2) :=
  network.2.2.2.1

example (π : (Fin 1 → Fin 3) → ℝ) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hstat : IsInvariantDistribution π (fullKernel potential 2)) :
    π = jointDistribution mass 2 := network.2.2.2.2.1 π hπ hπ1 hstat

example : (∑ ζ : Fin 1 → Fin 3,
    if spikeOf ζ = (fun _ => true) then jointDistribution mass 2 ζ else 0) = 3 / 4 := by
  simpa [mass] using (network.2.2.2.2.2.1 (fun _ => true)).symm

example : (∑ ζ : Fin 1 → Fin 3,
    if spikeOf ζ = (fun _ => false) then jointDistribution mass 2 ζ else 0) = 1 / 4 := by
  simpa [mass] using (network.2.2.2.2.2.1 (fun _ => false)).symm

example (x : Fin 1 → Fin 3) :
    Filter.Tendsto (fun n => kernelPow (fullKernel potential 2) n x (state 2))
      Filter.atTop (nhds (3 / 8)) := by
  have h := network.2.2.2.2.2.2.1 x (state 2)
  norm_num [joint_state] at h
  exact h

example (x : Fin 1 → Fin 3) : Filter.Tendsto
    (fun n => ∑ ζ : Fin 1 → Fin 3,
      if spikeOf ζ = (fun _ => true) then kernelPow (fullKernel potential 2) n x ζ else 0)
    Filter.atTop (nhds (3 / 4)) := by
  simpa [mass] using network.2.2.2.2.2.2.2 x (fun _ => true)

private noncomputable def coupledMass (z : Fin 2 → Bool) : ℝ :=
  if z 0 = z 1 then 3 / 8 else 1 / 8

private noncomputable def coupledPotential (z : Fin 2 → Bool) (k : Fin 2) : ℝ :=
  Real.log
    (WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
      coupledMass z k true /
      WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
        coupledMass z k false)

private lemma coupled_mass_positive (z : Fin 2 → Bool) : 0 < coupledMass z := by
  by_cases h : z 0 = z 1 <;> norm_num [coupledMass, h]

private lemma coupled_mass_normalized : ∑ z : Fin 2 → Bool, coupledMass z = 1 := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp coupledMass]
  norm_num [coupledMass, Fintype.sum_prod_type, finTwoArrowEquiv, piFinTwoEquiv]

private lemma coupled_potential_zero (z : Fin 2 → Bool) :
    coupledPotential z 0 = if z 1 then Real.log 3 else Real.log (1 / 3) := by
  cases h : z 1 <;>
    norm_num [coupledPotential, coupledMass, h,
      WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability]

example : coupledPotential (fun _ => false) 0 ≠ coupledPotential (fun _ => true) 0 := by
  intro h
  simp only [coupled_potential_zero, Bool.false_eq_true, ↓reduceIte] at h
  have he : (1 / 3 : ℝ) = 3 := Real.log_injOn_pos (by norm_num) (by norm_num) h
  norm_num at he

local notation "coupledNetwork" => target_distribution_invariant_under_refractory_spiking
  2 2 (by norm_num) coupledMass coupledPotential coupled_mass_positive coupled_mass_normalized
  (fun _ _ => rfl)

example : IsInvariantDistribution (jointDistribution coupledMass 2) (fullKernel coupledPotential 2) :=
  coupledNetwork.2.2.2.1

private lemma coupled_joint_active :
    jointDistribution coupledMass 2 (fun _ => (2 : Fin 3)) = 3 / 32 := by
  norm_num [jointDistribution, spikeOf, coupledMass, Fin.sum_univ_succ]

example : (∑ ζ : Fin 2 → Fin 3,
    if spikeOf ζ = (fun _ => true) then jointDistribution coupledMass 2 ζ else 0) = 3 / 8 := by
  simpa [coupledMass] using (coupledNetwork.2.2.2.2.2.1 (fun _ => true)).symm

example (x : Fin 2 → Fin 3) :
    Filter.Tendsto (fun n => kernelPow (fullKernel coupledPotential 2) n x (fun _ => 2))
      Filter.atTop (nhds (3 / 32)) := by
  simpa only [coupled_joint_active] using coupledNetwork.2.2.2.2.2.2.1 x (fun _ => 2)

end DomainsTest.Biology.Neuroscience.RefractorySpikingInvariance

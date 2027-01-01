/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.CurrentSumLFP
import Mathlib.Tactic.NormNum

/-! # Tests for the current-sum LFP proxy

A two-neuron network, a pyramidal cell and an interneuron projecting to each other, with the
page's membrane time constants, threshold, reset potential, refractory periods and latency, rise
time `1` and decay time `2` for every synapse and unit efficacies. The tests evaluate pulses
before and after their arrival, their area, the resting network, and the LFP as a sum of
currents.
-/

public section

namespace DomainsTest.Biology.Neuroscience.CurrentSumLFP

open Domains.Biology.Neuroscience.CurrentSumLFP

/-- The two-neuron test network: neuron `0` is a pyramidal cell and neuron `1` an interneuron,
each presynaptic to the other. -/
noncomputable def net : Network 2 where
  pop k := if k = 0 then .pyramidal else .interneuron
  pre k := if k = 0 then {1} else {0}
  τm
    | .pyramidal => 20
    | .interneuron => 10
  Vthr := 18
  Vres := 11
  τref
    | .pyramidal => 2
    | .interneuron => 1
  τL := 1
  τr _ _ := 1
  τd _ _ := 2
  J _ _ := 1
  Jext _ := 1
  τm_pos p := by cases p <;> norm_num
  τr_pos _ _ := one_pos
  τr_lt_τd _ _ := one_lt_two
  J_nonneg _ _ := zero_le_one
  Jext_nonneg _ := zero_le_one

/-- A spike at time `0` has no effect before the latency `1` has elapsed. -/
example : net.pulse .pyramidal .ampa 1 0 (1 / 2) = 0 := by
  rw [net.pulse_eq]
  norm_num [net]

/-- One time unit after its arrival, the AMPA pulse onto the pyramidal cell is
`20 (e^{-1/2} - e^{-1})`. -/
example : net.pulse .pyramidal .ampa 1 0 2 =
    20 * (Real.exp (-(1 / 2)) - Real.exp (-1)) := by
  rw [net.pulse_eq]
  norm_num [net]

/-- The pulse onto the pyramidal cell has area `τm J = 20`, onto the interneuron `10`. -/
example : ∫ t, net.pulse .pyramidal .gaba 1 3 t = 20 ∧
    ∫ t, net.pulse .interneuron .ampa 1 3 t = 10 := by
  refine ⟨?_, ?_⟩
  · rw [(net.pulse_impulseResponse .pyramidal .gaba 1 3).2.2.2.2.2.2]
    norm_num [net]
  · rw [(net.pulse_impulseResponse .interneuron .ampa 1 3).2.2.2.2.2.2]
    norm_num [net]

/-- After its arrival the pulse follows `τd I' = -I + x`. -/
example : HasDerivAt (net.pulse .pyramidal .ampa 1 0)
    ((-net.pulse .pyramidal .ampa 1 0 2 +
      WantedExt.Biology.SynapticKernel.synInput (net.τm .pyramidal * 1) (net.τr .ampa .pyramidal)
        (2 - (0 + net.τL))) / net.τd .ampa .pyramidal) 2 :=
  ((net.pulse_impulseResponse .pyramidal .ampa 1 0).2.2.2.1 2 (by norm_num [net])).2

/-- The silent network at rest is a trajectory on `[0, 100]`, with zero LFP. -/
example : net.IsTrajectory (fun _ => ∅) (fun _ => ∅) (fun _ _ => 0) 100 ∧
    net.lfp (fun _ => ∅) (fun _ => ∅) 5 = 0 := by
  have h := net.isTrajectory_rest (by norm_num [net]) 100
  exact ⟨h.1, h.2 5⟩

/-- With one spike of each neuron and one external spike, the LFP is the sum of the currents onto
the pyramidal cell, which are nonnegative. -/
example :
    let spikes : Fin 2 → Finset ℝ := fun _ => {0}
    let ext : Fin 2 → Finset ℝ := fun _ => {1}
    0 ≤ net.current spikes ext .gaba 0 4 ∧
      net.lfp spikes ext 4 = ∑ k ∈ Finset.univ.filter (fun k => net.pop k = .pyramidal),
        (net.current spikes ext .ampa k 4 + net.current spikes ext .gaba k 4) := by
  intro spikes ext
  have h := net.lfp_eq_sum spikes ext 4
  exact ⟨h.1 .gaba 0, h.2⟩

end DomainsTest.Biology.Neuroscience.CurrentSumLFP

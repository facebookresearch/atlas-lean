/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.ConductanceBasedSynapse

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for conductance-based synapses

`DomainsTest.Biology.Neuroscience.ConductanceBasedSynapse.channels` gives three
conductances equal to the square of time, with
`DomainsTest.Biology.Neuroscience.ConductanceBasedSynapse.reversals` equal to `1`, `-1`,
and `0`. The examples exercise all classifications, positive conductance and a strictly
shorter time constant, both current signs, both causes of zero current, and passive reduction.
`DomainsTest.Biology.Neuroscience.ConductanceBasedSynapse.interval_eq` computes the
nontrivial reversal interval. The integral-curve examples test the capacitance-scaled
field with applied current and forward invariance from an interior initial voltage.
`DomainsTest.Biology.Neuroscience.ConductanceBasedSynapse.decaying_curve` supplies a
nonconstant integral curve with constant positive synaptic conductances.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press (2001),
Ch. 5, §5.8, Eqs. (5.33)–(5.35).
https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/
W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*,
Cambridge University Press (2014), Ch. 3, §3.1. https://doi.org/10.1017/CBO9781107447615
-/

namespace DomainsTest.Biology.Neuroscience.ConductanceBasedSynapse

open WantedExt.Biology.ConductanceBasedSynapseWanted
open scoped BigOperators

private noncomputable def channels (_ : Fin 3) (t : ℝ) : ℝ := t ^ 2

private def reversals (k : Fin 3) : ℝ := if k = 0 then 1 else if k = 1 then -1 else 0

local notation "properties" =>
  conductanceBasedSynapse 3 (by norm_num) 6 2 0 (by norm_num) (by norm_num)
    channels reversals (fun _ t => sq_nonneg t)

example : Excitatory 0 (reversals 0) ∧ HyperpolarizingInhibitory 0 (reversals 1) ∧
    ShuntingInhibitory 0 (reversals 2) := by
  exact ⟨(properties.1 0).1.mpr (by norm_num [reversals]),
    (properties.1 1).2.1.mpr (by norm_num [reversals]),
    (properties.1 2).2.2.mpr (by norm_num [reversals])⟩

example : 2 ≤ totalConductance 3 2 channels 1 ∧
    0 < totalConductance 3 2 channels 1 ∧
    0 < effectiveTimeConstant 3 6 2 channels 1 ∧
    effectiveTimeConstant 3 6 2 channels 1 ≤ 6 / 2 ∧
    effectiveTimeConstant 3 6 2 channels 1 = 6 / 5 ∧
    effectiveTimeConstant 3 6 2 channels 1 < 6 / 2 := by
  have h := properties.2.1 1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    by norm_num [effectiveTimeConstant, totalConductance, channels],
    by norm_num [effectiveTimeConstant, totalConductance, channels]⟩

example : 0 - reversals 0 < 0 ∧ synapticCurrent (channels 0 1) 0 (reversals 0) ≤ 0 :=
  (properties.2.2.1 0 1 0).1 (by norm_num [reversals])

example : 0 < 2 - reversals 0 ∧ 0 ≤ synapticCurrent (channels 0 1) 2 (reversals 0) :=
  (properties.2.2.1 0 1 2).2.1 (by norm_num [reversals])

example : synapticCurrent (channels 0 0) 2 (reversals 0) = 0 ∧
    synapticCurrent (channels 0 1) 1 (reversals 0) = 0 ∧
    synapticCurrent (channels 0 1) 2 (reversals 0) ≠ 0 := by
  refine ⟨(properties.2.2.1 0 0 2).2.2.mpr (Or.inl (by norm_num [channels])),
    (properties.2.2.1 0 1 1).2.2.mpr (Or.inr (by norm_num [reversals])), ?_⟩
  intro hzero
  rcases (properties.2.2.1 0 1 2).2.2.mp hzero with h | h <;>
    norm_num [channels, reversals] at h

example : effectiveTimeConstant 3 6 2 channels 0 = 3 ∧
    membraneField 3 6 2 0 channels reversals (fun _ => 3) 0 4 = -5 / 6 := by
  have h := properties.2.2.2.1 0 (fun _ => by norm_num [channels])
  constructor
  · convert h.1 using 1
    norm_num
  · convert h.2 4 3 using 1
    norm_num

private theorem interval_eq : reversalInterval 3 0 reversals = Set.Icc (-1) 1 := by
  classical
  have himage : Finset.univ.image reversals = {1, -1, 0} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [reversals]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num [reversals]⟩
      · exact ⟨1, by norm_num [reversals]⟩
      · exact ⟨2, by norm_num [reversals]⟩
  unfold reversalInterval
  simp only [himage]
  norm_num [Finset.min'_insert, Finset.max'_insert]

example (V : ℝ → ℝ)
    (hV : IsIntegralCurveOn V (membraneField 3 6 2 0 channels reversals (fun _ => 2))
      (Set.Icc 0 2)) :
    HasDerivWithinAt (fun s => 6 * V s) (-5 * V 1 + 2) (Set.Icc 0 2) 1 := by
  have h := (properties.2.2.2.2 0 2 (by norm_num) (fun _ => 2) V hV).1 1 (by norm_num)
  convert h using 1
  norm_num [channels, reversals, Fin.sum_univ_three]
  ring

example (V : ℝ → ℝ)
    (hV : IsIntegralCurveOn V (membraneField 3 6 2 0 channels reversals (fun _ => 0))
      (Set.Icc 0 2)) (hinit : V 0 = 1 / 2) :
    ∀ t ∈ Set.Icc 0 2, -1 ≤ V t ∧ V t ≤ 1 := by
  have h := (properties.2.2.2.2 0 2 (by norm_num) (fun _ => 0) V hV).2
    (fun _ _ => rfl) (by rw [interval_eq, hinit]; norm_num)
  intro t ht
  simpa only [interval_eq, Set.mem_Icc] using h ht

private theorem decaying_curve :
    IsIntegralCurveOn (fun t => Real.exp (-(5 / 6) * t) / 2)
      (membraneField 3 6 2 0 (fun _ _ => 1) reversals (fun _ => 0)) (Set.Icc 0 2) := by
  intro t _
  convert (((hasDerivAt_id t).const_mul (-(5 / 6) : ℝ)).exp.div_const 2).hasDerivWithinAt
    using 1 <;> norm_num [membraneField, synapticCurrent, reversals, Fin.sum_univ_three]
  ring

example : ∀ t ∈ Set.Icc (0 : ℝ) 2, -1 ≤ Real.exp (-(5 / 6) * t) / 2 ∧
    Real.exp (-(5 / 6) * t) / 2 ≤ 1 := by
  have h := (conductanceBasedSynapse 3 (by norm_num) 6 2 0 (by norm_num) (by norm_num)
    (fun _ _ => 1) reversals (by intros; norm_num)).2.2.2.2
    0 2 (by norm_num) (fun _ => 0) _ decaying_curve
  have hmaps := h.2 (fun _ _ => rfl) (by rw [interval_eq]; norm_num)
  intro t ht
  simpa only [interval_eq, Set.mem_Icc] using hmaps ht

end DomainsTest.Biology.Neuroscience.ConductanceBasedSynapse

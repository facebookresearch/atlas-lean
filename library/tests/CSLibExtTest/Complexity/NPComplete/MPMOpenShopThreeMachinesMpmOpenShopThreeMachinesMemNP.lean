/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import CSLibExt.Complexity.NPComplete.MPMOpenShopThreeMachinesMpmOpenShopThreeMachinesMemNP

/-!
# Tests for membership in NP of `OMPM3||C_max`

The membership theorem is unfolded to its polynomial certificate bound and verifier, applied to
the encoding of a concrete yes-instance (one stage with machine set `{M_1, M_2}`, two jobs with
processing times `2` and `3`, and bound `K = 3`, met by running the jobs in parallel on the two
machines), and applied to the empty bitstring, which decodes to no instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

open MetaMathlibExt BitstringEncoding
open MPMFlowShopThreeMachines (MPMFlowShopInstance WellFormed)

/-- The theorem, restated. -/
example : mpmOpenShopThreeMachinesDec ∈ Cslib.Complexity.NP :=
  mpmOpenShopThreeMachines_mem_NP

/-- Unfolded: a polynomial bound and a polynomial-time verifier exist. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧ ∀ x, mpmOpenShopThreeMachinesDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  mpmOpenShopThreeMachines_mem_NP

/-- A small yes-instance: one stage with machine set `{M_1, M_2}`, two jobs of lengths `2` and
`3`, and `K = 3`. -/
private def sample : MPMFlowShopInstance :=
  ((1, [[2], [3]], 3), [[0, 1]])

private theorem sample_wellFormed : WellFormed sample := by
  unfold WellFormed MPMFlowShopThreeMachines.MPMWellFormed FlowShopScheduling.WellFormed
  decide

/-- Both jobs start at time `0`, job `J_1` on `M_1` and job `J_2` on `M_2`. -/
private theorem sample_feasible : MPMOpenShopThreeMachinesFeasible sample := by
  refine ⟨fun _ _ => 0, fun j _ => Fin.castLE (by decide) j, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i s
    fin_cases i <;> fin_cases s <;> simp [sample]
  · intro i s s' h
    fin_cases s
    fin_cases s'
    exact absurd rfl h
  · intro i s i' s' h e
    fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;> simp_all [sample]
  · intro j
    fin_cases j <;>
      simp [MultipurposeFlowShopPrecedenceMakespan.completionTime, sample]

/-- The encoding of the sample is a yes-instance, so it has a short accepted certificate. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode sample).length ∧ R (bitEncode sample, w) = true := by
  obtain ⟨p, R, hR, h⟩ := mpmOpenShopThreeMachines_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp [mpmOpenShopThreeMachinesDec, bitDecode_bitEncode, sample_wellFormed, sample_feasible]

/-- The empty bitstring decodes to no instance, so no short certificate is accepted for it. -/
example : ∀ p : Polynomial ℕ, ∀ R : List Bool × List Bool → Bool,
    (∀ x, mpmOpenShopThreeMachinesDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) →
    ¬ ∃ w : List Bool, w.length ≤ p.eval 0 ∧ R ([], w) = true := by
  intro p R h hw
  have hd : mpmOpenShopThreeMachinesDec [] = false := rfl
  have := (h []).mpr hw
  rw [hd] at this
  exact Bool.false_ne_true this

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

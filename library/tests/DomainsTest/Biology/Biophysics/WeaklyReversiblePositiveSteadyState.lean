/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.WeaklyReversiblePositiveSteadyState
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for positive steady states of weakly reversible systems

The active species has two reversible pairs of complexes: `-1 ⇌ 0` and `1/2 ⇌ 3/2`.
Their forward-to-reverse rate ratios differ, so the pairs cannot both balance separately.
Four complexes, two linkage classes and one stoichiometric dimension give deficiency one.
The second species is conserved. We also test the singleton class of a network without reactions.
-/

namespace DomainsTest.Biology.Biophysics.WeaklyReversiblePositiveSteadyState

open MathlibExt.Biology.Dynamics
open WantedExt.Biology.Biophysics.WeaklyReversiblePositiveSteadyStateWanted

private noncomputable def endpoint (high upper s : Bool) : ℝ :=
  if s then 0 else (if high then 1 / 2 else -1) + if upper then 1 else 0

private noncomputable def pairs : RealExponentNetwork Bool (Bool × Bool) where
  src r := endpoint r.1 r.2
  prod r := endpoint r.1 (!r.2)

private def rates (r : Bool × Bool) : ℝ := if r.2 then 1 else if r.1 then 3 else 2

private lemma reversible : pairs.IsWeaklyReversible := by
  rintro ⟨h, b⟩
  exact Relation.ReflTransGen.single ⟨(h, !b), rfl, by cases b <;> rfl⟩

private lemma spectator {v : Bool → ℝ} (hv : v ∈ pairs.stoichiometricSubspace) : v true = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨r, rfl⟩ := hm
    simp [RealExponentNetwork.reactionVector, pairs, endpoint]
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h => simp [h]

private lemma active_at_one : pairs.massActionField rates 1 false = 3 := by
  norm_num [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, pairs,
    rates, endpoint, Fintype.sum_prod_type, Fintype.sum_bool]

example : ∃ x : Bool → ℝ, (∀ s, 0 < x s) ∧ x true = 1 ∧ x false ≠ 1 ∧
    pairs.massActionField rates x = 0 := by
  have hk : ∀ r, 0 < rates r := by rintro ⟨b, a⟩; cases b <;> cases a <;> norm_num [rates]
  obtain ⟨x, hx, hclass, hsteady⟩ := exists_pos_steadyState_mem_class pairs reversible hk
    (x₀ := 1) (fun _ => zero_lt_one)
  have hs : x true = 1 := sub_eq_zero.mp (spectator hclass)
  refine ⟨x, hx, hs, ?_, hsteady⟩
  intro ha
  have he : x = 1 := by funext s; cases s <;> assumption
  rw [he] at hsteady
  have h := congrFun hsteady false
  norm_num [active_at_one] at h

example (N : RealExponentNetwork Unit Empty) {x₀ : Unit → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ x, x = x₀ ∧ N.massActionField Empty.elim x = 0 := by
  obtain ⟨x, _, hmem, hzero⟩ := exists_pos_steadyState_mem_class N (fun r => r.elim)
    (k := Empty.elim) (fun r => r.elim) hx₀
  refine ⟨x, sub_eq_zero.mp ?_, hzero⟩
  simpa [RealExponentNetwork.stoichiometricSubspace, Set.range_eq_empty] using hmem

end DomainsTest.Biology.Biophysics.WeaklyReversiblePositiveSteadyState

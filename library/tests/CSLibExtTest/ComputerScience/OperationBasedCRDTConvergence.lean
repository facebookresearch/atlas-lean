/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.OperationBasedCRDTConvergence
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Tests for operation-based CRDT convergence

## Main results

`CSLibExtTest.ComputerScience.OperationBasedCRDTConvergence.weightedCounter_observations`
specializes the convergence theorem to additive natural-number states with threshold preconditions,
then derives eventual consistency and equality at independent observations.

The concrete trace checks local issues, remote deliveries, causal dependencies, concurrent
occurrences with distinct effects, and receipts that name receipts and deliver no update.
Its two replicas apply different chronological orders and converge at distinct observation ticks.
Threshold checks include disabled operations, an enabling causal prefix, and preservation under
concurrent application.

M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, "Conflict-free replicated data types",
*SSS 2011*, LNCS 6976, Springer, 2011; INRIA research report RR-7687, Theorem 2.2.
-/

namespace CSLibExtTest.ComputerScience.OperationBasedCRDTConvergence

open Cslib.Distributed Cslib.Distributed.Replication LamportClock

private def counterEffect (weight : ℕ → ℕ) (u s : ℕ) : ℕ := s + weight u

private def counterEnabled (threshold : ℕ → ℕ) (u s : ℕ) : Prop := threshold u ≤ s

/-- `CSLibExtTest.ComputerScience.OperationBasedCRDTConvergence.weightedCounter_observations`
derives eventual consistency and equality of independently observed natural-number counter states.
The threshold condition requires each causally ready occurrence to be enabled; nonnegative
increments preserve other enabled operations. -/
private theorem weightedCounter_observations
    {Replica : Type*} [DecidableEq Replica]
    (H : History Replica ℕ ℕ) (tr : ℕ → List (Event Replica))
    (initial : ℕ) (weight threshold : ℕ → ℕ)
    (hempty : tr 0 = [])
    (hprefix : ∀ t t', t ≤ t' → (tr t).IsPrefix (tr t'))
    (hcausal : ∀ t, CausalDelivery (tr t))
    (hcommon : ∀ r, H.states 0 r = initial)
    (hdelivered : ∀ r t u, u ∈ H.delivered r t ↔ u ∈ replicaUpdates (tr t) r)
    (hstates : ∀ r t, H.states t r =
      (replicaUpdates (tr t) r).foldl (fun s u => counterEffect weight u s) (H.states 0 r))
    (honce : ∀ r t, (replicaUpdates (tr t) r).Nodup)
    (hcomplete : ∀ t u (issue : Event Replica),
      (tr t)[u]? = some issue → issue.recvFrom = none →
      ∀ r, ∃ t' ≥ t, u ∈ H.delivered r t')
    (hterminate : Termination H)
    (hready : ∀ t (xs : List ℕ) u (issue : Event Replica),
      validUpdatePrefix (tr t) initial (counterEffect weight) (counterEnabled threshold) xs →
      (tr t)[u]? = some issue → issue.recvFrom = none → u ∉ xs →
      (∀ v, Relation.TransGen (DirectlyBefore (tr t)) v u → v ∈ xs) →
      threshold u ≤ xs.foldl (fun s v => counterEffect weight v s) initial) :
    EventualConsistency H (Setoid.ker (id : ℕ → ℕ)) ∧
      ∀ i j, H.correct i → H.correct j → ∀ t t',
        H.delivered i t = H.delivered j t' → H.states t i = H.states t' j := by
  have hc := strongEventualConsistency_of_concurrent_commute H (Setoid.ker (id : ℕ → ℕ))
    tr initial (counterEffect weight) (counterEnabled threshold)
    hempty hprefix hcausal hcommon hdelivered hstates honce hcomplete hterminate
    (by
      intro u s s' h
      change s = s' at h
      change counterEffect weight u s = counterEffect weight u s'
      exact congrArg (counterEffect weight u) h)
    (fun _ _ _ h => by change _ = _ at h; subst h; rfl)
    (by
      intro t a b ea eb ha han hb hbn hab hnab hnba xs hx hax hbx s hena henb
      change threshold a ≤ s at hena
      change threshold b ≤ s at henb
      change threshold a ≤ s + weight b ∧ threshold b ≤ s + weight a ∧
        (s + weight a) + weight b = (s + weight b) + weight a
      omega)
    hready
  exact ⟨hc.eventualConsistency, hc.2.1⟩

private def sample : List (Event Bool) :=
  [⟨false, none⟩, ⟨true, some 0⟩, ⟨true, none⟩, ⟨false, none⟩,
    ⟨true, some 3⟩, ⟨false, some 2⟩, ⟨false, some 4⟩, ⟨true, some 6⟩]

private def weights (u : ℕ) : ℕ := if u = 0 then 1 else if u = 2 then 2 else 4

private def thresholds (u : ℕ) : ℕ := if u = 0 then 0 else 1

private theorem chronological_orders :
    replicaUpdates sample false = [0, 3, 2] ∧ replicaUpdates sample true = [0, 2, 3] := by
  decide

private theorem receipt_chain_ignored :
    replicaUpdates (sample.take 6) false = replicaUpdates sample false ∧
      replicaUpdates (sample.take 6) true = replicaUpdates sample true := by
  decide

private theorem duplicate_delivery_detected :
    (replicaUpdates sample false).Nodup ∧ (replicaUpdates sample true).Nodup ∧
      ¬(replicaUpdates (sample ++ [⟨false, some 2⟩]) false).Nodup := by
  decide

private theorem independent_observations :
    replicaUpdates (sample.take 5) true ≠ replicaUpdates (sample.take 6) false ∧
      (replicaUpdates (sample.take 5) true).toFinset =
        (replicaUpdates (sample.take 6) false).toFinset ∧
      (replicaUpdates (sample.take 5) true).foldl (fun s u => counterEffect weights u s) 0 = 7 ∧
      (replicaUpdates (sample.take 6) false).foldl (fun s u => counterEffect weights u s) 0 = 7 := by
  decide

private theorem enabled_after_causal_prefix :
    ¬counterEnabled thresholds 2 0 ∧ ¬counterEnabled thresholds 3 0 ∧
      counterEnabled thresholds 2 (counterEffect weights 0 0) ∧
      counterEnabled thresholds 3 (counterEffect weights 0 0) ∧
      counterEnabled thresholds 2 (counterEffect weights 3 1) ∧
      counterEnabled thresholds 3 (counterEffect weights 2 1) ∧
      counterEffect weights 3 (counterEffect weights 2 1) =
        counterEffect weights 2 (counterEffect weights 3 1) := by
  simp [counterEnabled, counterEffect, weights, thresholds]

private theorem sample_wellFormed : WellFormed sample := by
  intro j e i hj hr
  have hb : j < 8 := (List.getElem?_eq_some_iff.mp hj).choose
  interval_cases j <;> simp [sample] at hj <;> subst e <;> simp_all <;> omega

private theorem causal_dependencies : DirectlyBefore sample 0 2 ∧ DirectlyBefore sample 0 3 := by
  constructor
  · exact ⟨⟨false, none⟩, ⟨true, none⟩, rfl, rfl, rfl, rfl,
      1, by decide, ⟨true, some 0⟩, rfl, rfl, Or.inr rfl⟩
  · exact ⟨⟨false, none⟩, ⟨false, none⟩, rfl, rfl, rfl, rfl,
      0, by decide, ⟨false, none⟩, rfl, rfl, Or.inl rfl⟩

private theorem valid_enabling_prefix :
    validUpdatePrefix sample 0 (counterEffect weights) (counterEnabled thresholds) [0] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro u hu
    have hu' : u = 0 := by simpa using hu
    subst u
    exact ⟨⟨false, none⟩, rfl, rfl⟩
  · intro ys u zs he
    have hlen := congrArg List.length he
    have hy : ys = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    subst ys
    have hu : u = 0 := by simpa using (List.cons.inj he).1.symm
    subst u
    refine ⟨?_, ?_⟩
    · intro v hv
      have := lt_of_transGen_directlyBefore sample_wellFormed hv
      omega
    · simp [counterEnabled, thresholds]

private theorem concurrent_occurrences :
    ¬Relation.TransGen (DirectlyBefore sample) 2 3 ∧
      ¬Relation.TransGen (DirectlyBefore sample) 3 2 := by
  constructor
  · intro h
    cases h with
    | single hd =>
      obtain ⟨ea, eb, ha, han, hb, hbn, k, hk, ek, he, hp, hr⟩ := hd
      simp [sample] at ha hb
      subst ea eb
      interval_cases k <;> simp [sample] at he <;> subst ek <;> simp_all
    | tail hc hd =>
      have h₁ := lt_of_transGen_directlyBefore sample_wellFormed hc
      have h₂ := hd.lt sample_wellFormed
      omega
  · intro h
    have := lt_of_transGen_directlyBefore sample_wellFormed h
    omega

end CSLibExtTest.ComputerScience.OperationBasedCRDTConvergence

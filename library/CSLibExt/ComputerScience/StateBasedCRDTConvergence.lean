/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.MonotonicSemilattice
public import CSLibExt.Computability.Distributed.StrongEventualConsistency
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Order.Bounds.Basic

/-!
# Payload convergence of state-based CRDT histories with payload-preserving queries

For a monotonic semilattice state-based object, every snapshot payload of a history that
starts from the initial state, whose steps are no-ops, fresh local updates, or merges of
earlier snapshots, and that satisfies eventual delivery and method termination, is the least
upper bound of the initial state and the payloads produced by its delivered update
occurrences. Snapshots with equal delivered sets therefore have equal payloads even at
different ticks, and the history is strongly eventually consistent under payload equality.

## Main results

`Cslib.Distributed.Replication.stateBased_strongEventualConsistency` proves the least-upper-bound
characterization of snapshot payloads, payload equality from equal delivered sets, and strong
eventual consistency under payload equality for monotonic semilattice state-based objects.

## References

M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, *Conflict-free replicated data
types*, SSS 2011, LNCS 6976; [INRIA RR-7687](https://www.lip6.fr/Marc.Shapiro/papers/RR-7687.pdf),
Theorem 2.1, with the explicit payload-observation convention stated in
`Cslib.Distributed.Replication.stateBased_strongEventualConsistency`.
-/

namespace Cslib.Distributed.Replication

/-- **Payload convergence of state-based CRDT histories with payload-preserving queries.**
A monotonic semilattice state-based object has strongly eventually consistent payload histories when
eventual delivery and method termination hold. Every replica starts at the object's initial state.
Each step is a no-op with unchanged payload and no deliveries, a local update with a singleton
delivery, or a merge with an earlier replica snapshot that delivers exactly that snapshot's
cumulative occurrences. A local update's recorded pre-state is its actual current state and its
post-state is computed by the object's recorded update method, including its arguments. Each
occurrence has a fixed origin replica and tick, and is fresh across all replicas before that tick,
so its ID cannot identify two update executions, including simultaneous executions at distinct
replicas.

These execution constraints imply that every snapshot payload is the least upper bound of
the common initial state and the payloads produced by its delivered update occurrences.
Consequently, equal delivered sets imply equal payload states, even at different ticks.
Deliveries are counted strictly before the snapshot tick. Eventual delivery concerns correct
replicas; termination concerns every started method, with no correctness guard.

Payload changes in this model are only updates and merges. Queries are observations; a query
execution can be represented by a no-op only if it leaves the payload unchanged. The object's
query preservation law alone does not ensure this convention for arbitrary query executions.
Strong eventual consistency uses payload equality. Neither a bottom initial state, monotone
update functions, nor a finite replica type is required.

Source: M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, *Conflict-free replicated data
types*, SSS 2011, LNCS 6976; [INRIA RR-7687](https://www.lip6.fr/Marc.Shapiro/papers/RR-7687.pdf),
Theorem 2.1, with the explicit payload-observation convention above. -/
public theorem stateBased_strongEventualConsistency
    {Replica UpdateId State Query Update : Type*} {Result : Query → Type*}
    [SemilatticeSup State]
    (obj : StateBasedReplicatedObject State Query Result Update)
    (H : History Replica UpdateId State)
    (eventOrigin : UpdateId → Replica × ℕ)
    (eventMethod : UpdateId → Update) (eventPreState : UpdateId → State)
    (hMonotonic : obj.IsMonotonicSemilattice)
    (hInitial : ∀ r, H.states 0 r = obj.initial)
    (hSteps : ∀ r t,
      (H.states (t + 1) r = H.states t r ∧
        (↑(H.deliveries t r) : Set UpdateId) = ∅) ∨
      (∃ u, eventOrigin u = (r, t) ∧
        (∀ j, u ∉ H.delivered j t) ∧
        eventPreState u = H.states t r ∧
        H.states (t + 1) r = obj.update (eventMethod u) (H.states t r) ∧
        (↑(H.deliveries t r) : Set UpdateId) = {u}) ∨
      (∃ j t', t' < t ∧
        H.states (t + 1) r = obj.merge (H.states t r) (H.states t' j) ∧
        (↑(H.deliveries t r) : Set UpdateId) = H.delivered j t'))
    (hDelivery : EventualDelivery H) (hTermination : Termination H) :
    (∀ r t,
      IsLUB (insert obj.initial
        ((fun u => obj.update (eventMethod u) (eventPreState u)) '' H.delivered r t))
        (H.states t r)) ∧
    (∀ (i j : Replica) (t t' : ℕ), H.delivered i t = H.delivered j t' →
      H.states t i = H.states t' j) ∧
    StrongEventualConsistency H ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩ := by
  have hMerge : ∀ s t, obj.merge s t = s ⊔ t := hMonotonic.1
  have hInfl : ∀ (method : Update) (s : State), s ≤ obj.update method s := hMonotonic.2.1
  have hSucc : ∀ (r : Replica) (t : ℕ),
      H.delivered r (t + 1) = H.delivered r t ∪ ↑(H.deliveries t r) := by
    intro r t
    ext u
    simp only [History.delivered]
    constructor
    · rintro ⟨k, hkt, hku⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hkt) with h | rfl
      · exact Or.inl ⟨k, h, hku⟩
      · exact Or.inr hku
    · rintro (⟨k, hk, hku⟩ | hku)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hku⟩
      · exact ⟨t, Nat.lt_succ_self t, hku⟩
  have hEmpty : ∀ r : Replica, H.delivered r 0 = ∅ := by
    intro r
    ext u
    simp only [History.delivered]
    constructor
    · rintro ⟨k, hk, -⟩
      exact absurd hk (Nat.not_lt_zero k)
    · intro h
      exact False.elim h
  have key : ∀ (t : ℕ) (r : Replica),
      IsLUB (insert obj.initial
        ((fun u => obj.update (eventMethod u) (eventPreState u)) '' H.delivered r t))
        (H.states t r) := by
    intro t₀
    refine Nat.strong_induction_on t₀ ?_
    intro t ih r
    cases t with
    | zero =>
        rw [hEmpty r, Set.image_empty, ← Set.singleton_def, hInitial r]
        exact isLUB_singleton
    | succ k =>
        rcases hSteps r k with ⟨hSt, hDl⟩ | ⟨u, -, -, hPre, hPost, hSing⟩ |
          ⟨j, t', hlt, hMrg, hDlM⟩
        · have hDeq : H.delivered r (k + 1) = H.delivered r k := by
            rw [hSucc r k, hDl, Set.union_empty]
          rw [hDeq, hSt]
          exact ih k (Nat.lt_succ_self k) r
        · have hD : H.delivered r (k + 1) = H.delivered r k ∪ {u} := by
            rw [hSucc r k, hSing]
          have hS : H.states (k + 1) r
              = obj.update (eventMethod u) (eventPreState u) := by
            rw [hPost, hPre]
          have hle : H.states k r
              ≤ obj.update (eventMethod u) (eventPreState u) := by
            rw [← hPre]
            exact hInfl (eventMethod u) (eventPreState u)
          have hImg : (fun u => obj.update (eventMethod u) (eventPreState u)) '' {u}
              = {obj.update (eventMethod u) (eventPreState u)} := Set.image_singleton
          have ihr := ih k (Nat.lt_succ_self k) r
          rw [hD, Set.image_union, hImg, Set.union_singleton, Set.insert_comm, hS]
          constructor
          · intro x hx
            rcases hx with rfl | hx
            · exact le_rfl
            · exact le_trans (ihr.1 hx) hle
          · intro c hc
            exact hc (Or.inl rfl)
        · have hD : H.delivered r (k + 1) = H.delivered r k ∪ H.delivered j t' := by
            rw [hSucc r k, hDlM]
          have hS : H.states (k + 1) r = H.states k r ⊔ H.states t' j := by
            rw [hMrg, hMerge]
          have ihr := ih k (Nat.lt_succ_self k) r
          have ihj := ih t' (lt_trans hlt (Nat.lt_succ_self k)) j
          rw [hD, Set.image_union, hS]
          constructor
          · intro x hx
            rcases hx with rfl | hx
            · exact le_trans (ihr.1 (Or.inl rfl)) le_sup_left
            · rcases hx with hxA | hxB
              · exact le_trans (ihr.1 (Or.inr hxA)) le_sup_left
              · exact le_trans (ihj.1 (Or.inr hxB)) le_sup_right
          · intro c hc
            apply sup_le
            · apply ihr.2
              intro x hx
              rcases hx with rfl | hxA
              · exact hc (Or.inl rfl)
              · exact hc (Or.inr (Or.inl hxA))
            · apply ihj.2
              intro x hx
              rcases hx with rfl | hxB
              · exact hc (Or.inl rfl)
              · exact hc (Or.inr (Or.inr hxB))
  have hEq : ∀ (i j : Replica) (t t' : ℕ), H.delivered i t = H.delivered j t' →
      H.states t i = H.states t' j := by
    intro i j t t' h
    have hi := key t i
    have hj := key t' j
    rw [h] at hi
    exact IsLUB.unique hi hj
  have hSC : StrongConvergence H ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩ := by
    intro i j _ _ t t' h
    exact hEq i j t t' h
  exact ⟨fun r t => key t r, hEq, ⟨hDelivery, hSC, hTermination⟩⟩

end Cslib.Distributed.Replication

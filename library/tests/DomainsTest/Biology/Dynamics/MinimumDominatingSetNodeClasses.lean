/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MinimumDominatingSetNodeClasses

/-!
# Tests for the node classes of minimum dominating set control

* The undirected star with centre `0` and leaves `1`, `2`: its only minimum dominating set is
  `{0}`, deleting the centre leaves two isolated nodes, so the centre is indispensable and hence
  critical, while a leaf is redundant and hence neutral.
* The directed network with edges `0 → 1`, `0 → 2` and `1 → 2`: node `0` is critical and neutral.
* Two isolated nodes: node `0` is critical and dispensable.
* A single undirected edge: both minimum dominating sets have one node, so node `0` is
  intermittent.
* The complete graph on three vertices: its domination number is `1`.
-/

set_option linter.privateModule false

namespace DomainsTest.Biology.Dynamics.MinimumDominatingSetNodeClasses

open WantedExt.Biology.OneStepControllabilityWanted
open Domains.Biology.Dynamics.MinimumDominatingSetNodeClasses

private theorem one_le_dominationNumber {m : ℕ} {E : Fin m → Fin m → Prop}
    (h0 : ¬ IsDominatingSet E ∅) : 1 ≤ dominationNumber E := by
  obtain ⟨U, hU, hc⟩ := exists_isDominatingSet_card_eq_dominationNumber E
  rw [← hc, Nat.one_le_iff_ne_zero]
  intro h
  exact h0 (Finset.card_eq_zero.1 h ▸ hU)

/-- Every minimum dominating set of a network with `N_D = 1` is a dominating singleton. -/
private theorem eq_singleton_of_isMinimumDominatingSet {m : ℕ} {E : Fin m → Fin m → Prop}
    (h1 : dominationNumber E = 1) {U : Finset (Fin m)} (hU : IsMinimumDominatingSet E U) :
    ∃ a, U = {a} ∧ IsDominatingSet E {a} := by
  obtain ⟨hdom, hc⟩ := isMinimumDominatingSet_iff.1 hU
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (hc.trans h1)
  exact ⟨a, rfl, hdom⟩

/-! ### The undirected star with centre `0` and leaves `1`, `2` -/

private abbrev star : Fin 3 → Fin 3 → Prop := fun i j => i ≠ j ∧ (i = 0 ∨ j = 0)

private theorem star_dominationNumber : dominationNumber star = 1 := by
  refine le_antisymm ((dominationNumber_le_card (U := {0}) ?_).trans (by decide))
    (one_le_dominationNumber ?_)
  · unfold IsDominatingSet
    decide
  · unfold IsDominatingSet
    decide

private theorem star_dominationNumber_deleteNode_zero :
    dominationNumber (deleteNode star 0) = 2 := by
  have key : ∀ U : Finset (Fin 2), IsDominatingSet (deleteNode star 0) U → U = Finset.univ := by
    unfold IsDominatingSet deleteNode
    decide
  obtain ⟨U, hU, hc⟩ := exists_isDominatingSet_card_eq_dominationNumber (deleteNode star 0)
  rw [← hc, key U hU]
  decide

private theorem star_isIndispensableNode_zero : IsIndispensableNode star 0 := by
  unfold IsIndispensableNode
  rw [star_dominationNumber, star_dominationNumber_deleteNode_zero]
  decide

example : IsCriticalNode star 0 := star_isIndispensableNode_zero.isCriticalNode

private theorem star_isRedundantNode_one : IsRedundantNode star 1 := by
  intro U hU
  have key : ∀ a : Fin 3, IsDominatingSet star {a} → a = 0 := by
    unfold IsDominatingSet
    decide
  obtain ⟨a, rfl, ha⟩ := eq_singleton_of_isMinimumDominatingSet star_dominationNumber hU
  simp [key a ha]

example : IsNeutralNode star 1 := star_isRedundantNode_one.isNeutralNode

-- Deleting a leaf leaves a single edge, dominated by either of its ends.
example : dominationNumber (deleteNode star 1) = 1 := by
  refine le_antisymm ((dominationNumber_le_card (U := {0}) ?_).trans (by decide))
    (one_le_dominationNumber ?_)
  · unfold IsDominatingSet deleteNode
    decide
  · unfold IsDominatingSet deleteNode
    decide

example : dominationNumber star ≤ dominationNumber (deleteNode star 0) + 1 :=
  dominationNumber_le_dominationNumber_deleteNode_add_one

/-! ### The directed network with edges `0 → 1`, `0 → 2` and `1 → 2` -/

private abbrev chain : Fin 3 → Fin 3 → Prop := fun j i => j < i

private theorem chain_dominationNumber : dominationNumber chain = 1 := by
  refine le_antisymm ((dominationNumber_le_card (U := {0}) ?_).trans (by decide))
    (one_le_dominationNumber ?_)
  · unfold IsDominatingSet
    decide
  · unfold IsDominatingSet
    decide

example : IsCriticalNode chain 0 ∧ IsNeutralNode chain 0 := by
  refine ⟨fun U hU => ?_, ?_⟩
  · have key : ∀ a : Fin 3, IsDominatingSet chain {a} → a = 0 := by
      unfold IsDominatingSet
      decide
    obtain ⟨a, rfl, ha⟩ := eq_singleton_of_isMinimumDominatingSet chain_dominationNumber hU
    simp [key a ha]
  · unfold IsNeutralNode
    rw [chain_dominationNumber]
    refine le_antisymm ((dominationNumber_le_card (U := {0}) ?_).trans (by decide))
      (one_le_dominationNumber ?_)
    · unfold IsDominatingSet deleteNode
      decide
    · unfold IsDominatingSet deleteNode
      decide

/-! ### Two isolated nodes -/

private abbrev isolated : Fin 2 → Fin 2 → Prop := fun _ _ => False

private theorem isolated_eq_univ : ∀ U : Finset (Fin 2), IsDominatingSet isolated U →
    U = Finset.univ := by
  unfold IsDominatingSet
  decide

private theorem isolated_dominationNumber : dominationNumber isolated = 2 := by
  obtain ⟨U, hU, hc⟩ := exists_isDominatingSet_card_eq_dominationNumber isolated
  rw [← hc, isolated_eq_univ U hU]
  decide

example : IsCriticalNode isolated 0 ∧ IsDispensableNode isolated 0 := by
  refine ⟨fun U hU => by simp [isolated_eq_univ U hU.1], ?_⟩
  unfold IsDispensableNode
  rw [isolated_dominationNumber]
  exact (dominationNumber_le_card (isDominatingSet_univ _)).trans_lt (by decide)

/-! ### A single undirected edge -/

private abbrev edge : Fin 2 → Fin 2 → Prop := fun i j => i ≠ j

private theorem edge_dominationNumber : dominationNumber edge = 1 := by
  refine le_antisymm ((dominationNumber_le_card (U := {0}) ?_).trans (by decide))
    (one_le_dominationNumber ?_)
  · unfold IsDominatingSet
    decide
  · unfold IsDominatingSet
    decide

example : IsIntermittentNode edge 0 := by
  refine isIntermittentNode_iff.2 ⟨⟨{0}, isMinimumDominatingSet_iff.2 ⟨?_, ?_⟩, by simp⟩,
    ⟨{1}, isMinimumDominatingSet_iff.2 ⟨?_, ?_⟩, by decide⟩⟩
  · unfold IsDominatingSet
    decide
  · rw [edge_dominationNumber]
    rfl
  · unfold IsDominatingSet
    decide
  · rw [edge_dominationNumber]
    rfl

/-! ### The complete graph on three vertices -/

example : (⊤ : SimpleGraph (Fin 3)).dominationNumber = 1 := by
  rw [← dominationNumber_adj]
  refine le_antisymm ((dominationNumber_le_card (U := {0}) ?_).trans (by decide))
    (one_le_dominationNumber ?_)
  · unfold IsDominatingSet
    decide
  · unfold IsDominatingSet
    decide

end DomainsTest.Biology.Dynamics.MinimumDominatingSetNodeClasses

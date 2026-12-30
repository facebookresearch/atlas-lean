/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexCoverHighDegree
public import Mathlib.Logic.Relation

/-!
# Exhaustive vertex deletion in Buss's reduction

The active set determines the current induced graph. All degrees and edge counts refer
to that graph. A run may take any eligible vertex and ends in rejection or with a graph
and a residual budget for the subsequent edge-count test.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.BussReduction

variable {V : Type*}

/-- The active vertices and the remaining integer budget.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
structure State (V : Type*) where
  /-- The vertices still present. Their number is `active.card`. -/
  active : Finset V
  /-- The current budget, with a negative value denoting infeasibility. -/
  budget : ℤ

/-- Initially every vertex is active and the whole input budget is available.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
def start [Fintype V] (k : ℤ) : State V := ⟨Finset.univ, k⟩

/-- The graph on the remaining vertices, induced from the original graph.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
abbrev State.graph (x : State V) (G : SimpleGraph V) : SimpleGraph x.active :=
  G.induce (x.active : Set V)

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reject a negative budget, or a zero budget with a positive count of unordered edges.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
def Reject (x : State V) : Prop :=
  x.budget < 0 ∨ x.budget = 0 ∧ 0 < (x.graph G).edgeFinset.card

/-- After checking for rejection, erase any isolated vertex for free or select any vertex
whose current degree exceeds the budget and erase it at cost one.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
def Step (x y : State V) : Prop :=
  ¬ Reject G x ∧ ∃ v : x.active,
    ((x.graph G).degree v = 0 ∧ y = ⟨x.active.erase v.val, x.budget⟩) ∨
    (x.budget < ((x.graph G).degree v : ℤ) ∧ y = ⟨x.active.erase v.val, x.budget - 1⟩)

/-- A state can be returned if it passes the rejection test and admits no deletion.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
def Done (x : State V) : Prop := ¬ Reject G x ∧ ¬ ∃ y, Step G x y

/-- A terminal result is either rejection or the current induced graph with its budget.
The active set indexes the vertex type of the returned graph.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
def Result (x : State V) : Option (Σ s : Finset V, SimpleGraph s × ℤ) → Prop
  | none => Reject G x
  | some out => Done G x ∧ out = ⟨x.active, x.graph G, x.budget⟩

/-- An exhaustive run from budget `k` ends in rejection or returns the reduced instance
before the edge-count test. The page cites p. 21 for the positive input budget convention.
Here zero is tested explicitly and negative budgets denote infeasibility by convention.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, pp. 21–22, reductions VC.1 and
VC.2 and their exhaustive application, and pp. 4–6, changing budget and the zero-budget
test)][cygan2015parameterized] (not read; unverified) -/
def Run [Fintype V] (k : ℤ) (out : Option (Σ s : Finset V, SimpleGraph s × ℤ)) : Prop :=
  ∃ x, Relation.ReflTransGen (Step G) (start k) x ∧ Result G x out

/-- The zero-budget test detects precisely the original edges with both ends still active,
using `SimpleGraph.card_filter_edgeFinset_toFinset_subset`. -/
theorem reject_iff [Fintype V] (x : State V) :
    Reject G x ↔ x.budget < 0 ∨
      x.budget = 0 ∧ ∃ e ∈ G.edgeFinset, e.toFinset ⊆ x.active := by
  rw [Reject, ← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) x.active]
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter]

/-- A charged step erases a vertex in every cover within the current budget.
This uses `SimpleGraph.mem_of_card_le_of_lt_degree` on the active graph. -/
theorem Step.selected {x y : State V} (h : Step G x y) (hb : y.budget < x.budget) :
    ∃ v : x.active, y.active = x.active.erase v.val ∧
      ∀ C : Finset x.active, (x.graph G).IsVertexCover ↑C → (C.card : ℤ) ≤ x.budget → v ∈ C := by
  obtain ⟨_, v, ⟨_, rfl⟩ | ⟨hd, rfl⟩⟩ := h
  · exact (lt_irrefl x.budget hb).elim
  · refine ⟨v, rfl, fun C hC hc ↦ ?_⟩
    exact (x.graph G).mem_of_card_le_of_lt_degree C hC le_rfl (by omega)

/-- After the rejection test, a state can be returned exactly when all remaining degrees
are positive and at most the current budget. -/
theorem done_iff (x : State V) :
    Done G x ↔ ¬ Reject G x ∧ ∀ v : x.active,
      0 < (x.graph G).degree v ∧ ((x.graph G).degree v : ℤ) ≤ x.budget := by
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨hr, fun v ↦ ⟨Nat.pos_of_ne_zero fun hz ↦ ?_, le_of_not_gt fun hd ↦ ?_⟩⟩
    · exact hs ⟨_, hr, v, Or.inl ⟨hz, rfl⟩⟩
    · exact hs ⟨_, hr, v, Or.inr ⟨hd, rfl⟩⟩
  · rintro ⟨hr, hd⟩
    refine ⟨hr, ?_⟩
    rintro ⟨_, _, v, ⟨hz, _⟩ | ⟨hg, _⟩⟩
    · exact (hd v).1.ne' hz
    · exact (hd v).2.not_gt hg

/-- Every sequence of deletions terminates by strict descent of the active vertex count. -/
theorem wellFounded_step : WellFounded (fun y x ↦ Step G x y) := by
  apply Subrelation.wf _ (measure (fun x : State V ↦ x.active.card)).wf
  rintro y x ⟨_, v, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact Finset.card_erase_lt_of_mem v.property

/-- An exhaustive run has an outcome for every integer budget. -/
theorem exists_run [Fintype V] (k : ℤ) : ∃ out, Run G k out := by
  suffices ∀ x, ∃ out y, Relation.ReflTransGen (Step G) x y ∧ Result G y out from this (start k)
  intro x
  induction x using (wellFounded_step G).induction with
  | h x ih =>
    by_cases hr : Reject G x
    · exact ⟨none, x, .refl, hr⟩
    by_cases hs : ∃ y, Step G x y
    · obtain ⟨y, hxy⟩ := hs
      obtain ⟨out, z, hyz, hz⟩ := ih y hxy
      exact ⟨out, z, .head hxy hyz, hz⟩
    · exact ⟨some ⟨x.active, x.graph G, x.budget⟩, x, .refl, ⟨hr, hs⟩, rfl⟩

end Cslib.Complexity.BussReduction

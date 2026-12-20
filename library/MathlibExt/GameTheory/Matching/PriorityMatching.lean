/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingCycles
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card

/-!
# Priority-based matching and top trading cycles

The model follows the ATLAS article *Priority-based matching and top trading cycles*.
Unlike an endowment, an object's priority can give it a new head whenever an agent leaves.
Several objects can point to the same agent. There is no restriction on the relative sizes
of the two sides, and an agent can prefer the outside option to any or all objects.

`Problem.run` keeps track of the agents still present separately from the matching: an
agent who leaves without an object must not enter a later round. The available objects are
exactly those not assigned by the matching.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.PriorityMatching

open MathlibExt.Order Function HouseAllocation
open HouseAllocation.ControlRights (favorite_spec exists_favorite_eq_some)

/-- A priority-based matching problem on finite sets of agents `I` and objects `S`.
Agents rank the objects and their own outside option `none`; objects rank all agents.
In both strict total orders, `lt x y` puts `x` ahead of `y`. -/
structure Problem (I S : Type*) [Finite I] [Finite S] where
  /-- The agents' strict preferences. -/
  pref : I → StrictTotalOrder (Option S)
  /-- The objects' strict priorities. -/
  priority : S → StrictTotalOrder I

/-- A matching gives each agent an object or `none`, with no object given twice.
It need not respect preferences or priorities. -/
abbrev Assignment (I S : Type*) := {μ : I → Option S // IsSubmatching μ}

/-- A mechanism selects a matching for every pair of preference and priority profiles on
fixed finite sets of agents and objects. -/
abbrev Mechanism (I S : Type*) [Finite I] [Finite S] := Problem I S → Assignment I S

variable {I S : Type*} [Finite I] [Finite S] (p : Problem I S)

/-- At `p`, every agent weakly prefers `μ` to `ν` and at least one strictly prefers it.
Weak preference for `x` over `y` means there is no strict preference for `y` over `x`. -/
def Problem.ParetoDominates (μ ν : Assignment I S) : Prop :=
  (∀ i, ¬ (p.pref i).lt (ν.val i) (μ.val i)) ∧ ∃ i, (p.pref i).lt (μ.val i) (ν.val i)

/-- A matching is Pareto efficient at `p` if no matching Pareto dominates it there. -/
def Problem.IsParetoEfficient (μ : Assignment I S) : Prop :=
  ¬ ∃ ν, p.ParetoDominates ν μ

/-- Agent `i` and object `s` block `μ` if `i` prefers `s` to the current assignment and
`s` is free or its assignee has lower priority than `i` at `s`. -/
def Problem.Blocks (μ : Assignment I S) (i : I) (s : S) : Prop :=
  (p.pref i).lt (some s) (μ.val i) ∧
    (HouseUnmatched μ.val s ∨ ∃ j, μ.val j = some s ∧ (p.priority s).lt i j)

/-- Some agent strictly prefers being unassigned to the assignment under `μ`. -/
def Problem.BlockedByAgent (μ : Assignment I S) : Prop :=
  ∃ i, (p.pref i).lt none (μ.val i)

/-- A mechanism is Pareto efficient if every problem receives a Pareto-efficient outcome. -/
def Mechanism.IsParetoEfficient (φ : Mechanism I S) : Prop :=
  ∀ p : Problem I S, p.IsParetoEfficient (φ p)

open Classical in
/-- Strategy-proofness: for every problem and agent, no alternative strict preference report
produces a strictly better assignment under the agent's true ranking. Priorities and all
other reports stay fixed. -/
def Mechanism.IsStrategyProof (φ : Mechanism I S) : Prop :=
  ∀ (p : Problem I S) (i : I) (r : StrictTotalOrder (Option S)),
    ¬ (p.pref i).lt ((φ { p with pref := update p.pref i r }).val i) ((φ p).val i)

namespace Problem

-- The outside option is always available, even when no object remains.
def menu (μ : Assignment I S) : Set (Option S) :=
  {x | x.elim True (HouseUnmatched μ.val)}

/-- The agent's best option among the unassigned objects and `none`. Choosing `none`
means that no available object is acceptable. -/
noncomputable def choice (μ : Assignment I S) (i : I) : Option S :=
  (exists_favorite_eq_some (p.pref i) (S := menu μ) ⟨none, trivial⟩).choose

variable {A : Set I}

/-- The agent with highest priority at `s` among the nonempty set `A` of remaining agents. -/
noncomputable def first (hA : A.Nonempty) (s : S) : I :=
  (exists_favorite_eq_some (p.priority s) hA).choose

/-- Follow an agent's arrow through the chosen object to its highest-priority remaining
agent. An agent choosing the outside option instead points to itself. -/
noncomputable def pointer (hA : A.Nonempty) (μ : Assignment I S) (i : I) : I :=
  (p.choice μ i).elim i (p.first hA)

/-- The agents leaving this round: those on trading cycles and those taking the outside
option. The latter form fixed points of the agent-to-agent map, not trades. -/
noncomputable def departing (hA : A.Nonempty) (μ : Assignment I S) : Set I :=
  A ∩ periodicPts (p.pointer hA μ)

-- The two-step map stays in A, so a finite orbit reaches a departing agent.
theorem departing_nonempty (hA : A.Nonempty) (μ : Assignment I S) :
    (p.departing hA μ).Nonempty := by
  have hmap : Set.MapsTo (p.pointer hA μ) A A := by
    intro i hi
    unfold pointer
    cases p.choice μ i with
    | none => exact hi
    | some s => exact (favorite_spec (exists_favorite_eq_some (p.priority s) hA).choose_spec).1
  let _ := Fintype.ofFinite I
  exact ⟨_, hmap.iterate (Fintype.card I) hA.some_mem, iterate_card_mem_periodicPts _ _⟩

open Classical in
/-- Assign all departing agents their choices simultaneously. On a cycle, two agents
cannot take the same object: they would have the same successor. -/
noncomputable def trade (hA : A.Nonempty) (μ : Assignment I S) : Assignment I S := by
  refine ⟨fun i => if i ∈ p.departing hA μ then p.choice μ i else μ.val i, ?_⟩
  have free {i s} (h : p.choice μ i = some s) : HouseUnmatched μ.val s := by
    have hm : p.choice μ i ∈ menu μ :=
      (favorite_spec (exists_favorite_eq_some (p.pref i) (S := menu μ)
        ⟨none, trivial⟩).choose_spec).1
    rw [h] at hm
    exact hm
  intro i j s hi hj
  dsimp only at hi hj
  split_ifs at hi hj with hdi hdj hdj
  · apply (bijOn_periodicPts (p.pointer hA μ)).injOn hdi.2 hdj.2
    rw [pointer, pointer, hi, hj]
    rfl
  · exact absurd hj (free hi j)
  · exact absurd hi (free hj i)
  · exact μ.property i j s hi hj

open Classical in
/-- Complete the rounds from a set `A` of remaining agents and a matching `μ` recording
past trades. Remove every departing agent, even one whose choice was `none`. -/
noncomputable def run (A : Set I) (μ : Assignment I S) : Assignment I S :=
  if hA : A.Nonempty then run (A \ p.departing hA μ) (p.trade hA μ) else μ
termination_by A.ncard
decreasing_by
  obtain ⟨i, hi⟩ := p.departing_nonempty hA μ
  exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hi.1).2 hi⟩

end Problem

/-- **Top trading cycles for priority-based matching.** Start with all agents and objects.
In each round an agent points to its favourite remaining object above the outside option,
or leaves unassigned if there is none. Each remaining object points to the remaining agent
of highest priority. All agents on cycles receive the objects they point to and leave with
them. Repeat until all agents have left. Either finite set may be empty. -/
noncomputable def topTradingCycles : Mechanism I S :=
  fun p => p.run Set.univ ⟨fun _ => none, by simp [IsSubmatching]⟩

end MathlibExt.GameTheory.Matching.PriorityMatching

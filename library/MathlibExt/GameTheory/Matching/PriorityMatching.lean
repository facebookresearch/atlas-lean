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

## References

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I and Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency].
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.PriorityMatching

open MathlibExt.Order Function HouseAllocation
open HouseAllocation.ControlRights (favorite_spec exists_favorite_eq_some)

/-- A priority-based matching problem on finite sets of agents `I` and objects `S`.
Agents rank the objects and their own outside option `none`; objects rank all agents.
In both strict total orders, `lt x y` puts `x` ahead of `y`.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
structure Problem (I S : Type*) [Finite I] [Finite S] where
  /-- The agents' strict preferences. -/
  pref : I → StrictTotalOrder (Option S)
  /-- The objects' strict priorities. -/
  priority : S → StrictTotalOrder I

/-- A matching gives each agent an object or `none`, with no object given twice.
It need not respect preferences or priorities.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
abbrev Assignment (I S : Type*) := {μ : I → Option S // IsSubmatching μ}

/-- A mechanism selects a matching for every pair of preference and priority profiles on
fixed finite sets of agents and objects.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
abbrev Mechanism (I S : Type*) [Finite I] [Finite S] := Problem I S → Assignment I S

variable {I S : Type*} [Finite I] [Finite S] (p : Problem I S)

/-- At `p`, every agent weakly prefers `μ` to `ν` and at least one strictly prefers it.
Weak preference for `x` over `y` means there is no strict preference for `y` over `x`.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def Problem.ParetoDominates (μ ν : Assignment I S) : Prop :=
  (∀ i, ¬ (p.pref i).lt (ν.val i) (μ.val i)) ∧ ∃ i, (p.pref i).lt (μ.val i) (ν.val i)

/-- A matching is Pareto efficient at `p` if no matching Pareto dominates it there.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def Problem.IsParetoEfficient (μ : Assignment I S) : Prop :=
  ¬ ∃ ν, p.ParetoDominates ν μ

/-- Agent `i` and object `s` block `μ` if `i` prefers `s` to the current assignment and
`s` is free or its assignee has lower priority than `i` at `s`.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def Problem.Blocks (μ : Assignment I S) (i : I) (s : S) : Prop :=
  (p.pref i).lt (some s) (μ.val i) ∧
    (HouseUnmatched μ.val s ∨ ∃ j, μ.val j = some s ∧ (p.priority s).lt i j)

/-- Some agent strictly prefers being unassigned to the assignment under `μ`.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def Problem.BlockedByAgent (μ : Assignment I S) : Prop :=
  ∃ i, (p.pref i).lt none (μ.val i)

/-- A mechanism is Pareto efficient if every problem receives a Pareto-efficient outcome.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def Mechanism.IsParetoEfficient (φ : Mechanism I S) : Prop :=
  ∀ p : Problem I S, p.IsParetoEfficient (φ p)

open Classical in
/-- Strategy-proofness: for every problem and agent, no alternative strict preference report
produces a strictly better assignment under the agent's true ranking. Priorities and all
other reports stay fixed.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def Mechanism.IsStrategyProof (φ : Mechanism I S) : Prop :=
  ∀ (p : Problem I S) (i : I) (r : StrictTotalOrder (Option S)),
    ¬ (p.pref i).lt ((φ { p with pref := update p.pref i r }).val i) ((φ p).val i)

namespace Problem

/-- The options still available under `μ` are `none` and each object not yet assigned.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def menu (μ : Assignment I S) : Set (Option S) :=
  {x | x.elim True (HouseUnmatched μ.val)}

/-- The agent's best option among the unassigned objects and `none`. Choosing `none`
means that no available object is acceptable.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def choice (μ : Assignment I S) (i : I) : Option S :=
  (exists_favorite_eq_some (p.pref i) (S := menu μ) ⟨none, trivial⟩).choose

/-- The agents from `A` still present after those with no acceptable object have left.
Only these agents enter the priority comparisons, regardless of which object they want.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
def active (A : Set I) (μ : Assignment I S) : Set I := {i ∈ A | p.choice μ i ≠ none}

variable {A : Set I}

/-- The highest-priority agent at `s` in the nonempty set `A`.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def first (hA : A.Nonempty) (s : S) : I :=
  (exists_favorite_eq_some (p.priority s) hA).choose

/-- Follow an active agent's arrow through its chosen object to the highest-priority
active agent at that object. The self-pointer for `none` only extends the function
outside the active set.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def pointer (μ : Assignment I S) (h : (p.active A μ).Nonempty) (i : I) : I :=
  (p.choice μ i).elim i (p.first h)

/-- Active agents on trading cycles: following the two-step pointers a positive number
of times returns to the starting agent.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def traders (μ : Assignment I S) (h : (p.active A μ).Nonempty) : Set I :=
  p.active A μ ∩ periodicPts (p.pointer μ h)

-- When any agent wants an object, the active set contains a trading cycle.
theorem traders_nonempty (μ : Assignment I S) (h : (p.active A μ).Nonempty) :
    (p.traders μ h).Nonempty := by
  have hmap : Set.MapsTo (p.pointer μ h) (p.active A μ) (p.active A μ) := by
    intro i hi
    unfold pointer
    cases hc : p.choice μ i with
    | none => exact absurd hc hi.2
    | some s => exact (favorite_spec (exists_favorite_eq_some (p.priority s) h).choose_spec).1
  let _ := Fintype.ofFinite I
  exact ⟨_, hmap.iterate (Fintype.card I) h.some_mem, iterate_card_mem_periodicPts _ _⟩

open Classical in
/-- Assign all agents on trading cycles their choices simultaneously, retaining all other
assignments. Two traders cannot take the same object: they would have the same successor.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def trade (μ : Assignment I S) (h : (p.active A μ).Nonempty) : Assignment I S := by
  refine ⟨fun i => if i ∈ p.traders μ h then p.choice μ i else μ.val i, ?_⟩
  have free {i s} (h : p.choice μ i = some s) : HouseUnmatched μ.val s := by
    have hm : p.choice μ i ∈ menu μ :=
      (favorite_spec (exists_favorite_eq_some (p.pref i) (S := menu μ)
        ⟨none, trivial⟩).choose_spec).1
    rw [h] at hm
    exact hm
  intro i j s hi hj
  dsimp only at hi hj
  split_ifs at hi hj with hdi hdj hdj
  · apply (bijOn_periodicPts (p.pointer μ h)).injOn hdi.2 hdj.2
    rw [pointer, pointer, hi, hj]
    rfl
  · exact absurd hj (free hi j)
  · exact absurd hi (free hj i)
  · exact μ.property i j s hi hj

open Classical in
/-- Complete the rounds starting with agents `A` and past trades `μ`. If no agent in `A`
wants an available object, return `μ`. Otherwise trade along all cycles and continue with
only the active agents who did not trade.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def run (A : Set I) (μ : Assignment I S) : Assignment I S :=
  if h : (p.active A μ).Nonempty then
    run (p.active A μ \ p.traders μ h) (p.trade μ h)
  else μ
termination_by A.ncard
decreasing_by
  obtain ⟨i, hi⟩ := p.traders_nonempty μ h
  exact Set.ncard_lt_ncard ⟨fun _ hj => hj.1.1, fun hsub => (hsub hi.1.1).2 hi⟩

end Problem

/-- **Top trading cycles for priority-based matching.** Start with all agents and objects.
In each round an agent points to its favourite remaining object above the outside option,
or leaves unassigned if there is none. If nobody points to an object, stop. Otherwise
each remaining object points to the highest-priority agent among those still pointing
to some object. All agents on cycles receive the objects they point to and leave with
them before the next round. Either finite set may be empty.

Source: [Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux,
*Efficiency, justified envy, and incentives in priority-based matching*,
American Economic Review: Insights 2 (2020), 425–442
(Section I.A) (not read; unverified)][abdulkadiroglu2020efficiency]. -/
noncomputable def topTradingCycles : Mechanism I S :=
  fun p => p.run Set.univ ⟨fun _ => none, by simp [IsSubmatching]⟩

end MathlibExt.GameTheory.Matching.PriorityMatching

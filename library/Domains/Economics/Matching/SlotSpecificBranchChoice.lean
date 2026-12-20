/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Matching.BranchChoiceConditions
public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.SlotAssignment
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Slot-specific branch choice and the conditions on branch choice functions

The choice of a branch with slot-specific priorities, computed slot by slot
(`MathlibExt.GameTheory.Matching.SlotSpecificPriorities.branchChoice`), is a branch choice function
in the sense of `Domains.Economics.Matching.BranchChoiceConditions` (`branchChoiceFn`). For one
branch with two slots and two agents, two choices of slot priorities show that this choice
function need not be unilaterally substitutable and need not satisfy the law of aggregate demand
(`not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand`), and two such slot
priorities exist (`exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand`).
-/

public section

namespace Domains.Economics.Matching.SlotSpecificBranchChoice

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities
  Domains.Economics.Matching.BranchChoiceConditions
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

section ChoiceFunction

variable {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]

/-- **Branch choice function of a branch with slot-specific priorities.** In matching with
slot-specific priorities, let $X$ be a finite set of contracts, each naming an agent and a branch,
and let each branch $b$ have $q_b$ slots, listed in an order of precedence, each with a priority:
a strict total order on the contracts with $b$ and the slot's null contract. The choice $C_b(Y)$
of $b$ from a set $Y \subseteq X$ of offered contracts is computed slot by slot: in the order of
precedence, each slot takes the option it ranks highest among the null contract and the contracts
of $Y$ with $b$ whose agents the earlier slots have not taken, and $C_b(Y)$ is the set of the real
contracts taken. As a map from offered sets to chosen sets, $C_b$ is a choice function of $b$ on
$X$: from every $Y \subseteq X$ it chooses a subset of $Y$ whose contracts all name $b$. A branch
without slots chooses no contract.

Source: introduced here. -/
noncomputable def branchChoiceFn (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (b : B) : BranchChoiceFn (univ : Finset X) branch b where
  choose Y := branchChoice agent branch q slotPrio Y b
  choose_subset Y _ x hx := by
    obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.1 hx
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hℓ
    have hc := (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Y b ℓ).1
    rw [hm] at hc
    exact ((mem_slotCandidates_some agent branch q).1 hc).1
  choose_branch Y _ x hx := by
    obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.1 hx
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hℓ
    exact m.2

@[simp]
theorem branchChoiceFn_choose (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (b : B) (Y : Finset X) :
    (branchChoiceFn agent branch q slotPrio b).choose Y =
      branchChoice agent branch q slotPrio Y b := by
  simp only [branchChoiceFn]

end ChoiceFunction

/-! ### A branch with two slots and two agents -/

-- The agents of the contracts `x₁ = 0`, `x₂ = 1` and `y = 2`: agent `i = 0` holds `x₁` and `x₂`,
-- and agent `j = 1` holds `y`.
@[nolint docBlame]
def exampleAgent : Fin 3 → Fin 2 := ![0, 0, 1]

-- Every contract names the single branch.
@[nolint docBlame]
def exampleBranch : Fin 3 → Unit := fun _ => ()

-- The branch has two slots, `s¹ = 0` before `s² = 1`.
@[nolint docBlame]
abbrev twoSlots : Unit → ℕ := fun _ => 2

-- The position of a contract, or of the null contract, in the list `L` of contracts followed by
-- the null contract; every other contract comes after the null contract.
@[expose, nolint docBlame]
def listRank (L : List (Fin 3)) : Option { x : Fin 3 // exampleBranch x = () } → ℕ
  | none => L.length
  | some m => if m.val ∈ L then L.idxOf m.val else L.length + 1

-- A slot priority ranks the contracts of `L`, in this order, above the null contract, and the null
-- contract above every other contract: of two options, it ranks the one of smaller position higher.
@[expose, nolint docBlame]
def RanksAboveNull (o : StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = () }))
    (L : List (Fin 3)) : Prop :=
  ∀ m m', listRank L m < listRank L m' → o.lt m m'

variable {prio : ∀ b : Unit, Fin (twoSlots b) →
  StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b })}

-- The choices in the examples are computed from the slot assignments (`eq_slotAssignment`).
-- The slot assignment is the pair `(m₀, m₁)` when each `mℓ` is a candidate of slot `ℓ` that comes
-- before its other candidates in that slot's list.
private theorem slotAssignment_eq_of_listRank {L₀ L₁ : List (Fin 3)}
    (h₀ : RanksAboveNull (prio () 0) L₀) (h₁ : RanksAboveNull (prio () 1) L₁) {Y : Finset (Fin 3)}
    {m₀ m₁ : Option { x : Fin 3 // exampleBranch x = () }}
    (hm : ∀ ℓ : Fin 2,
      ![m₀, m₁] ℓ ∈ slotCandidates exampleAgent exampleBranch twoSlots Y () ![m₀, m₁] ℓ ∧
        ∀ m' ∈ slotCandidates exampleAgent exampleBranch twoSlots Y () ![m₀, m₁] ℓ,
          ![m₀, m₁] ℓ ≠ m' → listRank (![L₀, L₁] ℓ) (![m₀, m₁] ℓ) < listRank (![L₀, L₁] ℓ) m') :
    slotAssignment exampleAgent exampleBranch twoSlots prio Y () = ![m₀, m₁] := by
  symm
  refine eq_slotAssignment (agent := exampleAgent) (branch := exampleBranch) (q := twoSlots)
    (slotPrio := prio) fun ℓ => ⟨(hm ℓ).1, fun m' hm' hne => ?_⟩
  have hr := (hm ℓ).2 m' hm' hne
  fin_cases ℓ
  · exact h₀ _ _ hr
  · exact h₁ _ _ hr

-- The choice is the set of real contracts of the slot assignment.
private theorem branchChoice_eq_of_slotAssignment {Y : Finset (Fin 3)}
    {m₀ m₁ : Option { x : Fin 3 // exampleBranch x = () }}
    (h : slotAssignment exampleAgent exampleBranch twoSlots prio Y () = ![m₀, m₁]) :
    branchChoice exampleAgent exampleBranch twoSlots prio Y () =
      (m₀.map Subtype.val).toFinset ∪ (m₁.map Subtype.val).toFinset := by
  ext x
  rw [mem_branchChoice, h, mem_union]
  simp [Fin.exists_fin_two, Option.mem_toFinset]

/-- **Branch choice failures for every slot priority extending the examples' rankings.** In matching
with slot-specific priorities, take one branch $b$ with two slots, $s^1$ before $s^2$, two agents
$i$ and $j$, and three contracts with $b$: $x_1$ and $x_2$ of $i$ and $y$ of $j$ (in the formal
statement the contracts $x_1$, $x_2$ and $y$ are $0$, $1$ and $2$, and the agents $i$ and $j$ are
$0$ and $1$). Each slot priority is a strict total order on the three contracts and the slot's null
contract $\emptyset$, and $C_b$ is the choice function of $b$, computed slot by slot.

The choice function $C_b$ is unilaterally substitutable if, whenever the agent of a contract $z$ has
no contract in a set $Y$ of contracts and $z$ is not chosen from $Y \cup \{z\}$, then $z$ is not
chosen from $Y \cup \{z, z'\}$ either, for every contract $z'$. It satisfies the law of aggregate
demand if a larger offered set never yields fewer chosen contracts.

1. For any slot priorities in which $s^1$ ranks $x_1$ above $\emptyset$ and $\emptyset$ above $x_2$
   and $y$, and $s^2$ ranks $x_2$ above $y$, $y$ above $\emptyset$ and $\emptyset$ above $x_1$:
   $C_b(\{x_2, y\}) = \{x_2\}$ and $C_b(\{x_1, x_2, y\}) = \{x_1, y\}$, so $C_b$ is not
   unilaterally substitutable: take $Y = \{x_2\}$, $z = y$ and $z' = x_1$, although the agent $j$
   of $z$ has no contract in $Y$.
2. For any slot priorities in which $s^1$ ranks $x_1$ above $y$, $y$ above $\emptyset$ and
   $\emptyset$ above $x_2$, and $s^2$ ranks $x_2$ above $\emptyset$ and $\emptyset$ above $x_1$ and
   $y$: $C_b(\{x_2, y\}) = \{x_2, y\}$ has two contracts and $C_b(\{x_1, x_2, y\}) = \{x_1\}$
   has one, so $C_b$ does not satisfy the law of aggregate demand.

The contract $y$ plays the role of $y_2$ in the first example and of $y_1$ in the second.

Source: Derived here from the [statement that slot-specific branch choice can fail unilateral substitutability and the law of aggregate demand](https://github.com/facebookresearch/atlas-lean/blob/adf12ef2541ec281ab7806fdd644fb442d57c3ba/graph/roadmap/GameTheory/matching-markets/school-choice-and-priority-design/slot-specific-priorities/slot-specific-branch-choice-can-fail-unilateral-substitutability-and-the-law-of-aggregate-demand.md), which credits [Kominers and Sönmez, *Matching with slot-specific priorities: Theory* (Section 2.2, Examples 1 and 2)][kominers2016matching] (not read; unverified). -/
theorem not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand
    (prio prio' : ∀ b : Unit, Fin (twoSlots b) →
      StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }))
    (h : RanksAboveNull (prio () 0) [0] ∧ RanksAboveNull (prio () 1) [1, 2])
    (h' : RanksAboveNull (prio' () 0) [0, 2] ∧ RanksAboveNull (prio' () 1) [1]) :
    (branchChoice exampleAgent exampleBranch twoSlots prio {1, 2} () = {1} ∧
        branchChoice exampleAgent exampleBranch twoSlots prio {0, 1, 2} () = {0, 2} ∧
        ¬ IsUnilaterallySubstitutable exampleAgent
          (branchChoiceFn exampleAgent exampleBranch twoSlots prio ())) ∧
      branchChoice exampleAgent exampleBranch twoSlots prio' {1, 2} () = {1, 2} ∧
        branchChoice exampleAgent exampleBranch twoSlots prio' {0, 1, 2} () = {0} ∧
        ¬ SatisfiesLawOfAggregateDemand
          (branchChoiceFn exampleAgent exampleBranch twoSlots prio' ()) := by
  have e₁ : branchChoice exampleAgent exampleBranch twoSlots prio {1, 2} () = {1} := by
    rw [branchChoice_eq_of_slotAssignment (slotAssignment_eq_of_listRank (m₀ := none)
      (m₁ := some ⟨1, rfl⟩) h.1 h.2 (by decide))]
    decide
  have e₂ : branchChoice exampleAgent exampleBranch twoSlots prio {0, 1, 2} () = {0, 2} := by
    rw [branchChoice_eq_of_slotAssignment (slotAssignment_eq_of_listRank (m₀ := some ⟨0, rfl⟩)
      (m₁ := some ⟨2, rfl⟩) h.1 h.2 (by decide))]
    decide
  have e₃ : branchChoice exampleAgent exampleBranch twoSlots prio' {1, 2} () = {1, 2} := by
    rw [branchChoice_eq_of_slotAssignment (slotAssignment_eq_of_listRank (m₀ := some ⟨2, rfl⟩)
      (m₁ := some ⟨1, rfl⟩) h'.1 h'.2 (by decide))]
    decide
  have e₄ : branchChoice exampleAgent exampleBranch twoSlots prio' {0, 1, 2} () = {0} := by
    rw [branchChoice_eq_of_slotAssignment (slotAssignment_eq_of_listRank (m₀ := some ⟨0, rfl⟩)
      (m₁ := none) h'.1 h'.2 (by decide))]
    decide
  refine ⟨⟨e₁, e₂, fun hus => ?_⟩, e₃, e₄, fun hlad => ?_⟩
  · have hz := hus 2 (mem_univ _) 0 (mem_univ _) {1} (subset_univ _) (by decide)
      (by rw [branchChoiceFn_choose, show (insert 2 {1} : Finset (Fin 3)) = {1, 2} by decide, e₁]
          decide)
    rw [branchChoiceFn_choose,
      show (insert 2 (insert 0 {1}) : Finset (Fin 3)) = {0, 1, 2} by decide, e₂] at hz
    exact hz (by decide)
  · have hc := hlad {1, 2} (subset_univ _) {0, 1, 2} (subset_univ _) (by decide)
    rw [branchChoiceFn_choose, branchChoiceFn_choose, e₃, e₄] at hc
    exact absurd hc (by decide)

/-! ### Two priority profiles -/

-- The ranks, rank `0` at the top, of the first example's slots: slot `0` ranks `x₁`, `∅`, `x₂`,
-- `y`, and slot `1` ranks `x₂`, `y`, `∅`, `x₁`.
@[nolint docBlame]
def exampleRank₁ (ℓ : Fin 2) : Option { x : Fin 3 // exampleBranch x = () } → ℕ
  | none => ![1, 2] ℓ
  | some m => ![![0, 2, 3], ![3, 0, 1]] ℓ m.val

-- The ranks of the second example's slots: slot `0` ranks `x₁`, `y`, `∅`, `x₂`, and slot `1`
-- ranks `x₂`, `∅`, `x₁`, `y`.
@[nolint docBlame]
def exampleRank₂ (ℓ : Fin 2) : Option { x : Fin 3 // exampleBranch x = () } → ℕ
  | none => ![2, 1] ℓ
  | some m => ![![0, 3, 1], ![2, 0, 3]] ℓ m.val

private theorem exampleRank₁_injective (ℓ : Fin 2) : Function.Injective (exampleRank₁ ℓ) := by
  fin_cases ℓ <;> decide

private theorem exampleRank₂_injective (ℓ : Fin 2) : Function.Injective (exampleRank₂ ℓ) := by
  fin_cases ℓ <;> decide

-- The slot priorities of the first example, given by its ranks.
@[nolint docBlame]
def examplePrio₁ : ∀ b : Unit, Fin (twoSlots b) →
    StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b })
  | (), ℓ => rankOrder (exampleRank₁ ℓ) (exampleRank₁_injective ℓ)

-- The slot priorities of the second example, given by its ranks.
@[nolint docBlame]
def examplePrio₂ : ∀ b : Unit, Fin (twoSlots b) →
    StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b })
  | (), ℓ => rankOrder (exampleRank₂ ℓ) (exampleRank₂_injective ℓ)

-- The two profiles rank the examples' contracts as the hypotheses ask.
private theorem ranksAboveNull_examplePrio₁ :
    RanksAboveNull (examplePrio₁ () 0) [0] ∧ RanksAboveNull (examplePrio₁ () 1) [1, 2] := by
  simp only [RanksAboveNull, examplePrio₁, rankOrder]
  decide

private theorem ranksAboveNull_examplePrio₂ :
    RanksAboveNull (examplePrio₂ () 0) [0, 2] ∧ RanksAboveNull (examplePrio₂ () 1) [1] := by
  simp only [RanksAboveNull, examplePrio₂, rankOrder]
  decide

/-- **Slot-specific branch choice can fail unilateral substitutability and the law of aggregate
demand.** In matching with slot-specific priorities, the choice function $C_b$ of a branch $b$,
computed slot by slot, need not be unilaterally substitutable and need not satisfy the law of
aggregate demand. Take one branch $b$ with two slots, $s^1$ before $s^2$, two agents $i$ and $j$,
and three contracts with $b$: $x_1$ and $x_2$ of $i$ and $y$ of $j$ (in the formal statement the
contracts $x_1$, $x_2$ and $y$ are $0$, $1$ and $2$, and the agents $i$ and $j$ are $0$ and $1$).
Each slot priority is a strict total order on the three contracts and the slot's null contract
$\emptyset$.

The choice function $C_b$ is unilaterally substitutable if, whenever the agent of a contract $z$ has
no contract in a set $Y$ of contracts and $z$ is not chosen from $Y \cup \{z\}$, then $z$ is not
chosen from $Y \cup \{z, z'\}$ either, for every contract $z'$. It satisfies the law of aggregate
demand if a larger offered set never yields fewer chosen contracts.

1. There are slot priorities in which $s^1$ ranks $x_1$ above $\emptyset$ and $\emptyset$ above
   $x_2$ and $y$, and $s^2$ ranks $x_2$ above $y$, $y$ above $\emptyset$ and $\emptyset$ above
   $x_1$, and for them $C_b(\{x_2, y\}) = \{x_2\}$ and $C_b(\{x_1, x_2, y\}) = \{x_1, y\}$, so
   $C_b$ is not unilaterally substitutable: take $Y = \{x_2\}$, $z = y$ and $z' = x_1$, although
   the agent $j$ of $z$ has no contract in $Y$.
2. There are slot priorities in which $s^1$ ranks $x_1$ above $y$, $y$ above $\emptyset$ and
   $\emptyset$ above $x_2$, and $s^2$ ranks $x_2$ above $\emptyset$ and $\emptyset$ above $x_1$
   and $y$, and for them $C_b(\{x_2, y\}) = \{x_2, y\}$ has two contracts and
   $C_b(\{x_1, x_2, y\}) = \{x_1\}$ has one, so $C_b$ does not satisfy the law of aggregate
   demand.

The contract $y$ plays the role of $y_2$ in the first example and of $y_1$ in the second.

Source: Derived here from the [statement that slot-specific branch choice can fail unilateral substitutability and the law of aggregate demand](https://github.com/facebookresearch/atlas-lean/blob/adf12ef2541ec281ab7806fdd644fb442d57c3ba/graph/roadmap/GameTheory/matching-markets/school-choice-and-priority-design/slot-specific-priorities/slot-specific-branch-choice-can-fail-unilateral-substitutability-and-the-law-of-aggregate-demand.md), which credits [Kominers and Sönmez, *Matching with slot-specific priorities: Theory* (Section 2.2, Examples 1 and 2)][kominers2016matching] (not read; unverified). -/
theorem exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand :
    ∃ prio prio' : ∀ b : Unit, Fin (twoSlots b) →
        StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }),
      (RanksAboveNull (prio () 0) [0] ∧ RanksAboveNull (prio () 1) [1, 2]) ∧
      (RanksAboveNull (prio' () 0) [0, 2] ∧ RanksAboveNull (prio' () 1) [1]) ∧
      (branchChoice exampleAgent exampleBranch twoSlots prio {1, 2} () = {1} ∧
          branchChoice exampleAgent exampleBranch twoSlots prio {0, 1, 2} () = {0, 2} ∧
          ¬ IsUnilaterallySubstitutable exampleAgent
            (branchChoiceFn exampleAgent exampleBranch twoSlots prio ())) ∧
        branchChoice exampleAgent exampleBranch twoSlots prio' {1, 2} () = {1, 2} ∧
          branchChoice exampleAgent exampleBranch twoSlots prio' {0, 1, 2} () = {0} ∧
          ¬ SatisfiesLawOfAggregateDemand
            (branchChoiceFn exampleAgent exampleBranch twoSlots prio' ()) :=
  ⟨examplePrio₁, examplePrio₂, ranksAboveNull_examplePrio₁, ranksAboveNull_examplePrio₂,
    not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand examplePrio₁
      examplePrio₂ ranksAboveNull_examplePrio₁ ranksAboveNull_examplePrio₂⟩

end Domains.Economics.Matching.SlotSpecificBranchChoice

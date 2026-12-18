/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Basic

/-!
# Matching with slot-specific priorities

The model of Kominers and Sönmez (2016): agents with unit demand sign contracts with branches,
and each branch fills its slots in order of precedence, every slot taking the contract it ranks
highest among those whose agents the earlier slots have not taken. An outcome is stable when it
is individually rational and unblocked (`stableOutcomes`).

## Implementation notes

The definitions realize the wanted definition of Matching with slot-specific priorities with its
signature and docstring unchanged; the namespace is this module's. The set of stable outcomes is
the finite set of the sets of contracts that are stable outcomes.

## References

* S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
  Economics 11 (2016), 683–710, Section 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SlotSpecificPriorities

open MathlibExt.Order

def agentCandidates {I X : Type*} [DecidableEq X] [DecidableEq I]
    (agent : X → I) (Y : Finset X) (i : I) : Finset (Option { x : X // agent x = i }) :=
  (Y.subtype (fun x => agent x = i)).map
      { toFun := Option.some, inj' := fun _ _ h => Option.some_inj.mp h } ∪ {none}

def IsAgentChoice {I X : Type*} [DecidableEq X] [DecidableEq I]
    (agent : X → I) (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
    (Y : Finset X) (i : I) (m : Option { x : X // agent x = i }) : Prop :=
  m ∈ agentCandidates agent Y i ∧
    ∀ m' ∈ agentCandidates agent Y i, m ≠ m' → (pref i).lt m m'

def slotCandidates {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (Y : Finset X) (b : B) (taken : Fin (q b) → Option { x : X // branch x = b })
    (ℓ : Fin (q b)) : Finset (Option { x : X // branch x = b }) :=
  ((Y.subtype (fun x => branch x = b)).filter
    (fun a => ∀ ℓ' : Fin (q b), ℓ'.val < ℓ.val →
      Option.map (fun m : { x : X // branch x = b } => agent m.val) (taken ℓ') ≠
        some (agent a.val))).map
      { toFun := Option.some, inj' := fun _ _ h => Option.some_inj.mp h } ∪ {none}

def IsSlotChoice {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (Y : Finset X) (b : B) (taken : Fin (q b) → Option { x : X // branch x = b })
    (ℓ : Fin (q b)) (m : Option { x : X // branch x = b }) : Prop :=
  m ∈ slotCandidates agent branch q Y b taken ℓ ∧
    ∀ m' ∈ slotCandidates agent branch q Y b taken ℓ, m ≠ m' → (slotPrio b ℓ).lt m m'

def IsBranchChoice {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (Y : Finset X) (b : B) (C : Finset X) : Prop :=
  ∃ taken : Fin (q b) → Option { x : X // branch x = b },
    (∀ ℓ, IsSlotChoice agent branch q slotPrio Y b taken ℓ (taken ℓ)) ∧
    ∀ x, x ∈ C ↔ ∃ ℓ : Fin (q b), Option.map Subtype.val (taken ℓ) = some x

def IsOutcome {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ) (Y : Finset X) : Prop :=
  (∀ i : I, (Y.filter (fun x => agent x = i)).card ≤ 1) ∧
    ∀ b : B, (Y.filter (fun x => branch x = b)).card ≤ q b

def IsAgentIR {I X : Type*} [DecidableEq X] [DecidableEq I]
    (agent : X → I) (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
    (Y : Finset X) (i : I) : Prop :=
  (∀ (x : X) (h : agent x = i), x ∈ Y → IsAgentChoice agent pref Y i (some ⟨x, h⟩)) ∧
    ((∀ x ∈ Y, agent x ≠ i) → IsAgentChoice agent pref Y i none)

def IsBranchIR {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (Y : Finset X) (b : B) : Prop :=
  IsBranchChoice agent branch q slotPrio Y b (Y.filter (fun x => branch x = b))

def IsBlocked {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (Y : Finset X) : Prop :=
  ∃ (b : B) (Z C : Finset X), IsBranchChoice agent branch q slotPrio Y b C ∧ Z ≠ C ∧
    IsBranchChoice agent branch q slotPrio (Y ∪ Z) b Z ∧
    ∀ x ∈ Z, IsAgentChoice agent pref (Y ∪ Z) (agent x) (some ⟨x, rfl⟩)

def IsStable {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B) (q : B → ℕ)
    (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (Y : Finset X) : Prop :=
  (∀ i, IsAgentIR agent pref Y i) ∧ (∀ b, IsBranchIR agent branch q slotPrio Y b) ∧
    ¬ IsBlocked agent branch q pref slotPrio Y

/-- **Stable outcomes in matching with slot-specific priorities.** The set of stable outcomes of a
matching market with slot-specific priorities: the outcomes $Y$ (at most one contract per agent,
at most $q_b$ per branch) that are individually rational ($C_i(Y) = Y_i$ for every agent and
$C_b(Y) = Y_b$ for every branch) and unblocked (no branch $b$ and set $Z \ne C_b(Y)$ with
$Z = C_b(Y \cup Z)$ and $Z_i = C_i(Y \cup Z)$ for every agent with a contract in $Z$), where each
agent's choice is the $P_i$-best acceptable contract and each branch's choice $C_b(Y)$ is the set
of real contracts taken slot by slot in precedence order. Slot $s^\ell_b$, taken in the order
$\ell = 1, \dots, q_b$, takes the $\Pi^{s^\ell_b}$-maximal element of $Z_\ell$ together with the
null contract, where $Z_\ell$ is the set of contracts of $Y \cap X_b$ whose agents differ from
those of the real contracts taken by slots $1, \dots, \ell - 1$. Slots are indexed by `Fin (q b)`
in precedence order. Preferences and priorities are strict total orders in which `lt a b` means
`a` is ranked strictly above `b`, with `none` as the null contract; the contract type is finite.

Source: Scott Duke Kominers and Tayfun Sönmez, *Matching with slot-specific priorities: Theory*,
Theoretical Economics 11 (2016), 683–710, Section 2. <https://doi.org/10.3982/TE1839> -/
noncomputable def stableOutcomes {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]
    [DecidableEq B]
    (agent : X → I) (branch : X → B)
    (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
    (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b })) :
    { S : Finset (Finset X) //
      ∀ Y, Y ∈ S ↔ (IsOutcome agent branch q Y ∧
        IsStable agent branch q pref slotPrio Y) } := by
  classical
  exact ⟨Finset.univ.filter fun Y => IsOutcome agent branch q Y ∧
    IsStable agent branch q pref slotPrio Y, fun Y => by simp⟩

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities

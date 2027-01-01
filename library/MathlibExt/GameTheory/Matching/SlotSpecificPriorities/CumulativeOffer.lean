/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.SlotSpecificPriorities.SlotAssignment

/-!
# The cumulative offer process with slot-specific priorities

In the cumulative offer process, agents propose contracts one at a time, in an order fixed by a
proposal order, and each branch holds its choice from all the contracts offered to it so far. An
agent with no contract held proposes its most preferred acceptable contract that has not been
rejected, and the process stops when no agent can propose (`proposers_offerHistory_card`). The
cumulative offer mechanism maps the agents' preferences to the outcome of the process
(`cumulativeOfferMechanism`); a mechanism is strategy-proof or group strategy-proof when no agent,
or no group of agents, gains by misreporting (`IsStrategyProof`, `IsGroupStrategyProof`).

## Main definitions

* `cumulativeOfferMechanism`: the cumulative offer process and mechanism for a proposal order.
* `IsStrategyProof`, `IsGroupStrategyProof`: incentive properties of direct mechanisms.

## Implementation notes

The state of the process is the list of the proposals made so far. A branch holds its choice from
the contracts offered to it, so the contracts held are computed from the offers (`heldContracts`):
in each step only the branch of the new proposal changes what it holds, as in the source. A
proposal is always a contract not offered before (`proposal_not_mem`), so after as many steps as
there are contracts no agent can propose, and the process is run for that many steps.

## References

* S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
  Economics 11 (2016), 683–710, Section 3.2, Definition 6, and Section 3.4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SlotSpecificPriorities

open Finset MathlibExt.Order

/- A proposal order: a rule that, given the proposals made so far and the set of agents that may
propose, picks one of these agents. -/
structure ProposalOrder (I X : Type*) where
  /-- The agent picked. -/
  select : List X → (E : Finset I) → E.Nonempty → I
  /-- The agent picked may propose. -/
  select_mem : ∀ h E (hne : E.Nonempty), select h E hne ∈ E

variable {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
  (agent : X → I) (branch : X → B) (q : B → ℕ)
  (pref : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i }))
  (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))

/- The contracts held when the offers are `A`: each branch holds its choice from its offers. -/
noncomputable def heldContracts (A : Finset X) : Finset X :=
  (A.image branch).biUnion fun b => branchChoice agent branch q slotPrio A b

/- The acceptable contracts of agent `i` that have not been rejected, the offers being `A`: those
not offered, or offered and held. -/
noncomputable def openContracts (A : Finset X) (i : I) : Finset { x : X // agent x = i } := by
  classical
  exact univ.filter fun m => (pref i).lt (some m) none ∧
    (m.val ∉ A ∨ m.val ∈ heldContracts agent branch q slotPrio A)

/- The agents that may propose: those for whom no contract is held and who have an acceptable
contract not yet rejected. -/
noncomputable def proposers (A : Finset X) : Finset I :=
  (univ.image agent).filter fun i =>
    (∀ x ∈ heldContracts agent branch q slotPrio A, agent x ≠ i) ∧
      (openContracts agent branch q pref slotPrio A i).Nonempty

/- The contract agent `i` proposes: its most preferred acceptable contract not yet rejected. -/
noncomputable def proposal (A : Finset X) (i : I) : Option X :=
  if h : (openContracts agent branch q pref slotPrio A i).Nonempty then
    (best (pref i) ((openContracts agent branch q pref slotPrio A i).map
      ⟨some, fun _ _ e => Option.some_inj.1 e⟩) (h.map)).map Subtype.val
  else none

/- One step of the process, on the list of the proposals made so far. -/
noncomputable def offerStep (order : ProposalOrder I X) (h : List X) : List X :=
  if hE : (proposers agent branch q pref slotPrio h.toFinset).Nonempty then
    match proposal agent branch q pref slotPrio h.toFinset
        (order.select h (proposers agent branch q pref slotPrio h.toFinset) hE) with
    | some x => h ++ [x]
    | none => h
  else h

/- The proposals made in the first `n` steps. -/
noncomputable def offerHistory (order : ProposalOrder I X) (n : ℕ) : List X :=
  (offerStep agent branch q pref slotPrio order)^[n] []

/- The outcome of the cumulative offer process: the contracts held once no agent can propose. -/
noncomputable def cumulativeOfferOutcome (order : ProposalOrder I X) : Finset X :=
  heldContracts agent branch q slotPrio
    (offerHistory agent branch q pref slotPrio order (Fintype.card X)).toFinset

/-! ### The process stops within as many steps as there are contracts -/

variable {agent branch q pref slotPrio}

theorem mem_proposers {A : Finset X} {i : I} :
    i ∈ proposers agent branch q pref slotPrio A ↔
      i ∈ univ.image agent ∧ (∀ x ∈ heldContracts agent branch q slotPrio A, agent x ≠ i) ∧
        (openContracts agent branch q pref slotPrio A i).Nonempty := by
  simp only [proposers, mem_filter]

theorem mem_openContracts {A : Finset X} {i : I} {m : { x : X // agent x = i }} :
    m ∈ openContracts agent branch q pref slotPrio A i ↔
      (pref i).lt (some m) none ∧
        (m.val ∉ A ∨ m.val ∈ heldContracts agent branch q slotPrio A) := by
  classical
  simp [openContracts]

-- A proposer proposes one of its open contracts.
theorem exists_proposal {A : Finset X} {i : I}
    (hi : (openContracts agent branch q pref slotPrio A i).Nonempty) :
    ∃ m ∈ openContracts agent branch q pref slotPrio A i,
      proposal agent branch q pref slotPrio A i = some m.val := by
  simp only [proposal, hi, ↓reduceDIte]
  have hmem := best_mem (pref i) ((openContracts agent branch q pref slotPrio A i).map
      ⟨some, fun _ _ e => Option.some_inj.1 e⟩) (hi.map)
  rw [mem_map] at hmem
  obtain ⟨m, hm, he⟩ := hmem
  refine ⟨m, hm, ?_⟩
  rw [← he]
  rfl

-- The contract a proposer proposes has not been offered before.
theorem proposal_not_mem {A : Finset X} {i : I} {x : X}
    (hi : i ∈ proposers agent branch q pref slotPrio A)
    (hx : proposal agent branch q pref slotPrio A i = some x) : x ∉ A := by
  rw [mem_proposers] at hi
  obtain ⟨m, hm, hmx⟩ := exists_proposal hi.2.2
  rw [hx, Option.some_inj] at hmx
  subst hmx
  rw [mem_openContracts] at hm
  rcases hm.2 with h | h
  · exact h
  · exact absurd m.2 (hi.2.1 _ h)

-- Each step either adds a contract not offered before or leaves no proposer.
private theorem offerHistory_spec (order : ProposalOrder I X) (n : ℕ) :
    (offerHistory agent branch q pref slotPrio order n).Nodup ∧
      ((offerHistory agent branch q pref slotPrio order n).length = n ∨
        proposers agent branch q pref slotPrio
          (offerHistory agent branch q pref slotPrio order n).toFinset = ∅) := by
  induction n with
  | zero => exact ⟨List.nodup_nil, Or.inl rfl⟩
  | succ n ih =>
    have hstep : offerHistory agent branch q pref slotPrio order (n + 1) =
        offerStep agent branch q pref slotPrio order
          (offerHistory agent branch q pref slotPrio order n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    set h := offerHistory agent branch q pref slotPrio order n
    by_cases hE : (proposers agent branch q pref slotPrio h.toFinset).Nonempty
    · have hsel := order.select_mem h _ hE
      obtain ⟨m, -, hm⟩ := exists_proposal ((mem_proposers.1 hsel).2.2)
      have hnew := proposal_not_mem hsel hm
      have hlen : h.length = n := by
        rcases ih.2 with h' | h'
        · exact h'
        · exact absurd h' (nonempty_iff_ne_empty.1 hE)
      simp only [offerStep, hE, ↓reduceDIte, hm]
      refine ⟨List.nodup_append.2 ⟨ih.1, List.nodup_singleton _, ?_⟩, Or.inl (by simp [hlen])⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact fun e => hnew (List.mem_toFinset.2 (e ▸ ha))
    · simp only [offerStep, hE, ↓reduceDIte]
      exact ⟨ih.1, Or.inr (not_nonempty_iff_eq_empty.1 hE)⟩

/- After as many steps as there are contracts, no agent can propose: the process has stopped. -/
theorem proposers_offerHistory_card (order : ProposalOrder I X) :
    proposers agent branch q pref slotPrio
      (offerHistory agent branch q pref slotPrio order (Fintype.card X)).toFinset = ∅ := by
  obtain ⟨hnd, hlen | hE⟩ := offerHistory_spec (agent := agent) (branch := branch) (q := q)
    (pref := pref) (slotPrio := slotPrio) order (Fintype.card X)
  · -- Every contract has been offered.
    have huniv : (offerHistory agent branch q pref slotPrio order (Fintype.card X)).toFinset =
        univ := by
      apply eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen]
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨m, hm, hx⟩ := exists_proposal (mem_proposers.1 hi).2.2
    exact proposal_not_mem hi hx (huniv ▸ mem_univ _)
  · exact hE

/-! ### The mechanism and its incentive properties -/

variable (agent branch q slotPrio)

/-- **The fixed-order cumulative offer mechanism.** In matching with slot-specific
priorities, fix a *proposal order*: a rule that, at each step, selects one agent among those for
whom no branch currently holds a contract and who still have an acceptable contract not yet
rejected. The *cumulative offer process* for that order runs in steps $\ell = 1, 2, \dots$, each
branch $b$ keeping the set $A^\ell_b$ of all contracts offered to it before step $\ell$
($A^1_b = \emptyset$). In step $\ell$ the agent selected by the proposal order proposes his most
preferred acceptable contract $x^\ell$ that has not yet been rejected; branch $b(x^\ell)$ holds
$C_{b(x^\ell)}(A^\ell_{b(x^\ell)} \cup \{x^\ell\})$ and rejects the rest of that set, the other
branches keep what they held, and $A^{\ell+1}_{b(x^\ell)} = A^\ell_{b(x^\ell)} \cup \{x^\ell\}$.
The process stops when no agent can be selected, that is, when every agent with no held contract
has proposed all his acceptable contracts; its outcome is the set of contracts then held. For a
fixed proposal order, the *cumulative offer mechanism* maps each profile $P$ of agents'
preferences, the slots' priorities and precedence orders held fixed, to the outcome of the process
run with that order.

Here a proposal order selects the agent from the list of the proposals made so far and the set of
the agents that may propose, and the process is run for as many steps as there are contracts, a
step at which no agent can be selected leaving the offers unchanged.

Source: introduced here, for the cumulative offer process and the cumulative offer mechanism of
S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
Economics 11 (2016), 683–710, Section 3.2, Definition 6 (p. 692), and Section 3.4 (pp. 694–695),
which are stated there without fixing the order in which the agents propose. -/
noncomputable def cumulativeOfferMechanism (order : ProposalOrder I X)
    (P : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) : Finset X :=
  cumulativeOfferOutcome agent branch q P slotPrio order

/- The contract of agent `i` in a set of contracts, if it has one. -/
noncomputable def contractOf (Y : Finset X) (i : I) : Option { x : X // agent x = i } := by
  classical
  exact if h : ∃ x ∈ Y, agent x = i then
    some ⟨Classical.choose h, (Classical.choose_spec h).2⟩ else none

/-- **Strategy-proof direct mechanism.** In matching with slot-specific priorities, a direct
mechanism $\varphi$, which maps each profile $P$ of the agents' preferences to a set of contracts,
is *strategy-proof* if no agent $i$, profile $P$ and report $\bar P_i \ne P_i$ give
$\varphi(\bar P_i, P_{-i})$ an outcome that $i$ strictly prefers, under $P_i$, to $\varphi(P)$.

Here $i$ compares two sets of contracts by its contracts in them: a contract with agent $i$, if
there is one, and the null contract `none` otherwise.

Source: introduced here, for the strategy-proofness of S. D. Kominers and T. Sönmez, *Matching with
slot-specific priorities: Theory*, Theoretical Economics 11 (2016), 683–710, Section 3.4.1
(p. 695), which is stated there for mechanisms that select outcomes. -/
def IsStrategyProof
    (φ : (∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) → Finset X) : Prop :=
  ∀ (P : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) (i : I)
    (Pi : StrictTotalOrder (Option { x : X // agent x = i })), Pi ≠ P i →
      ¬ (P i).lt (contractOf agent (φ (Function.update P i Pi)) i) (contractOf agent (φ P) i)

/-- **Group strategy-proof direct mechanism.** In matching with slot-specific priorities, a
direct mechanism $\varphi$, which maps each profile $P$ of the agents' preferences to a set of
contracts, is *group strategy-proof* if no set $I'$ of agents, profile $P$ and reports
$\bar P_{I'} \ne P_{I'}$ make every member of $I'$ strictly better off, that is, give
$\varphi(\bar P_{I'}, P_{-I'})$ an outcome that every agent $i \in I'$ strictly prefers, under
$P_i$, to $\varphi(P)$.

Here $i$ compares two sets of contracts by its contracts in them: a contract with agent $i$, if
there is one, and the null contract `none` otherwise.

Source: introduced here, for the group strategy-proofness of S. D. Kominers and T. Sönmez,
*Matching with slot-specific priorities: Theory*, Theoretical Economics 11 (2016), 683–710,
Section 3.4.1 (p. 695), which is stated there for mechanisms that select outcomes. -/
def IsGroupStrategyProof
    (φ : (∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) → Finset X) : Prop :=
  ∀ (P P' : ∀ i : I, StrictTotalOrder (Option { x : X // agent x = i })) (I' : Finset I),
    (∃ i ∈ I', P' i ≠ P i) →
      ¬ ∀ i ∈ I', (P i).lt (contractOf agent (φ fun j => if j ∈ I' then P' j else P j) i)
        (contractOf agent (φ P) i)

variable {agent}

omit [Fintype X] [DecidableEq X] in
-- The contract of an agent in a set is its only contract there, when it has exactly one.
theorem contractOf_eq_some {Y : Finset X} {i : I} {x : X} (hx : x ∈ Y) (hxi : agent x = i)
    (hone : ∀ y ∈ Y, agent y = i → y = x) : contractOf agent Y i = some ⟨x, hxi⟩ := by
  have hex : ∃ x ∈ Y, agent x = i := ⟨x, hx, hxi⟩
  simp only [contractOf, hex, ↓reduceDIte, Option.some_inj, Subtype.mk.injEq]
  exact hone _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2

omit [Fintype X] [DecidableEq X] in
theorem contractOf_eq_none {Y : Finset X} {i : I} (h : ∀ y ∈ Y, agent y ≠ i) :
    contractOf agent Y i = none := by
  have hex : ¬ ∃ x ∈ Y, agent x = i := fun ⟨y, hy, hyi⟩ => h y hy hyi
  simp only [contractOf, hex, ↓reduceDIte]

end MathlibExt.GameTheory.Matching.SlotSpecificPriorities

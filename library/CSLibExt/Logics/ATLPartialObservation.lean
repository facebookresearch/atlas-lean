/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import Mathlib.Basic.Finite.Defs

/-!
# Concurrent games with partial observation

The transition relation governs histories, while the move table governs how strategies
extend them. Unlike `ATLStrategyContexts.Game`, a CGSO need not have a state, and its table
also has entries for unavailable move vectors. Observations compare states, not moves.

The definitions follow the ATLAS page *Concurrent game structures with partial observation*,
including its zero-based convention for outcomes.

## References

* [F. Laroussinie, N. Markey and A. Sangnier, *ATLsc with partial observation*
  (§2.1, pp. 44–45)][laroussinie2015atlscpartial] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.ATLStrategyContexts

universe u v w x

/-- A concurrent game structure with partial observation has finite state and agent types,
a finite nonempty common move type, and an observation equivalence for each agent.
Each state carries a set of atoms and offers each agent at least one move. The table sends
**every** joint move to a successor in the underlying relation, represented by a unit-labelled
transition system. No initial state is designated.

Source: [F. Laroussinie, N. Markey and A. Sangnier, *ATLsc with partial observation*
(§2.1, Definition 1, p. 44)][laroussinie2015atlscpartial] (not read; unverified) -/
structure CGSO (AP : Type u) (Agent : Type v) (Move : Type w) (State : Type x) where
  /-- The Kripke transition relation. -/
  lts : LTS State Unit
  /-- Atoms true at each state. -/
  label : State → Set AP
  /-- The state space is finite, possibly empty. -/
  finiteStates : Finite State
  /-- There are finitely many agents. -/
  finiteAgents : Finite Agent
  /-- There are finitely many moves. -/
  finiteMoves : Finite Move
  /-- The common move set is nonempty even if there are no agents. -/
  nonemptyMoves : Nonempty Move
  /-- Moves available to the agent at the given state. -/
  available : State → Agent → Set Move
  /-- No agent is left without a legal move. -/
  hasMove : ∀ q a, (available q a).Nonempty
  /-- The successor for each state and complete move vector. -/
  edge : State → (Agent → Move) → State
  /-- Every table entry follows the Kripke relation. -/
  edge_rel : ∀ q m, lts.Tr q () (edge q m)
  /-- States that each agent cannot distinguish. -/
  observation : Agent → Setoid State

namespace CGSO

variable {AP : Type u} {Agent : Type v} {Move : Type w} {State : Type x}
variable (G : CGSO AP Agent Move State)

/-- The standing full-availability convention: every move is legal everywhere for everyone. -/
def AllMovesAvailable : Prop := ∀ q a, G.available q a = Set.univ

/-- The observation family is uniform if all agents have the same equivalence relation. -/
def IsUniform : Prop := ∀ a b, G.observation a = G.observation b

/-- In a turn-based CGSO the owner's move determines the successor at each state, even
when comparing vectors that contain unavailable moves. -/
def IsTurnBased : Prop :=
  ∃ owner : State → Agent, ∀ q (m n : Agent → Move),
    m (owner q) = n (owner q) → G.edge q m = G.edge q n

/-- A nonempty finite path of states, with no specified start. Only the Kripke relation
is required. There is no extra tail on which a strategy could depend. -/
structure History where
  /-- The number of transitions, also the last index. -/
  steps : ℕ
  /-- The state at each position, starting at zero. -/
  state : Fin (steps + 1) → State
  /-- Consecutive states are related. -/
  follows : ∀ i : Fin steps, G.lts.Tr (state i.castSucc) () (state i.succ)

/-- An infinite path follows the Kripke relation at every step. -/
abbrev Run := {ρ : ℕ → State // G.lts.OmegaRun ρ}

variable {G}

/-- The length of a history counts states, including the first. -/
abbrev History.length (h : G.History) : ℕ := h.steps + 1

/-- The state at position `length - 1`. -/
def History.last (h : G.History) : State := h.state (Fin.last h.steps)

/-- The initial segment through position `i`, including that position. The finite-index
representation follows `History.take` in
`CSLibExt.TheoryOfComputation.PartialObservationStochasticGames`, but records only states. -/
def History.prefix (h : G.History) (i : Fin h.length) : G.History where
  steps := i.val
  state j := h.state (j.castLE i.isLt)
  follows j := h.follows (j.castLE (Nat.le_of_lt_succ i.isLt))

/-- The first `i + 1` states of a run, ending at position `i`. -/
def Run.prefix (ρ : G.Run) (i : ℕ) : G.History where
  steps := i
  state j := ρ.val j.val
  follows j := (ρ.property j.val).elim fun _ h => h

/-- Two histories are indistinguishable to `a` exactly when their lengths agree and `a`
cannot distinguish their states at any matching position. -/
def History.Indistinguishable (a : Agent) (h k : G.History) : Prop :=
  h.length = k.length ∧ ∀ (i : Fin h.length) (j : Fin k.length), i.val = j.val →
    (G.observation a).r (h.state i) (k.state j)

variable (G)

/-- A strategy chooses a legal move at the end of every history. -/
abbrev Strategy (a : Agent) := (h : G.History) → G.available h.last a

/-- With full availability, a strategy is equivalently an arbitrary map from histories to moves. -/
def strategyEquiv (full : G.AllMovesAvailable) (a : Agent) : G.Strategy a ≃ (G.History → Move) where
  toFun f h := (f h).val
  invFun f h := ⟨f h, by rw [full]; exact Set.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A memoryless strategy plays the same move whenever the last state agrees. -/
def IsMemoryless {a : Agent} (f : G.Strategy a) : Prop :=
  ∀ h k : G.History, h.last = k.last → (f h).val = (f k).val

/-- Memoryless strategies are exactly those whose moves factor through the last state. -/
theorem isMemoryless_iff {a : Agent} (f : G.Strategy a) :
    G.IsMemoryless f ↔ ∃ g : State → Move, ∀ h, (f h).val = g h.last := by
  constructor
  · intro hf
    let single : State → G.History := fun q => ⟨0, fun _ => q, fun i => Fin.elim0 i⟩
    exact ⟨fun q => (f (single q)).val, fun h => hf h (single h.last) rfl⟩
  · rintro ⟨g, hg⟩ h k he
    rw [hg, hg, he]

/-- A compatible strategy cannot distinguish histories that look the same to its agent. -/
def IsCompatible {a : Agent} (f : G.Strategy a) : Prop :=
  ∀ h k : G.History, h.Indistinguishable a k → (f h).val = (f k).val

/-- The strategies of coalition `A` assign one individual strategy to each member. -/
abbrev CoalitionStrategy (A : Set Agent) := (a : A) → G.Strategy a.val

/-- Coalition strategies compatible with each member's observation relation. -/
def compatibleStrategies (A : Set Agent) : Set (G.CoalitionStrategy A) :=
  {f | ∀ a, G.IsCompatible (f a)}

/-- Compatible coalition strategies in which every member plays memorylessly. -/
def compatibleMemorylessStrategies (A : Set Agent) : Set (G.CoalitionStrategy A) :=
  {f | f ∈ G.compatibleStrategies A ∧ ∀ a, G.IsMemoryless (f a)}

variable {G} {A B : Set Agent}

/-- Runs that start with `π` and respect `f` from the transition leaving its last state.
Each step needs some legal joint move; only coalition members are constrained by `f`,
which sees the whole run prefix through the current position. -/
def outcomes (π : G.History) (f : G.CoalitionStrategy A) : Set G.Run :=
  {ρ | (∀ j : Fin π.length, ρ.val j.val = π.state j) ∧
    ∀ i ≥ π.steps, ∃ m : Agent → Move, (∀ b, m b ∈ G.available (ρ.val i) b) ∧
      (∀ a : A, m a.val = (f a (Run.prefix ρ i)).val) ∧ ρ.val (i + 1) = G.edge (ρ.val i) m}

/-- Update `f` with `g`, giving `g` priority on the overlap of their coalitions. -/
noncomputable def update (g : G.CoalitionStrategy A) (f : G.CoalitionStrategy B) :
    G.CoalitionStrategy (A ∪ B) := by
  classical
  exact fun c => if hc : c.val ∈ A then g ⟨c.val, hc⟩ else f ⟨c.val, c.property.resolve_left hc⟩

/-- Keep exactly the members of `B` who are also in `A`. -/
def restrict (f : G.CoalitionStrategy B) (A : Set Agent) : G.CoalitionStrategy (B ∩ A) :=
  fun c => f ⟨c.val, c.property.1⟩

/-- Remove the members of `A` from the strategy for `B`. -/
def revoke (f : G.CoalitionStrategy B) (A : Set Agent) : G.CoalitionStrategy (B \ A) :=
  fun c => f ⟨c.val, c.property.1⟩

end CGSO

end Cslib.Logic.ATLStrategyContexts

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.EpsilonNA.Basic

/-!
# Untimed automata and trace inclusion

An untimed automaton is a CSLib ε-automaton with a nonempty set of start states.
Its labels are `Option Action`: `none` is the single internal action, and `some a` is external.
A move is a saturated multistep transition along a finite visible word. Finite traces form
the automaton's language when every state is accepting. Infinite executions are CSLib runs
starting in the same start set and having no last state. Traces retain exactly the external
actions in their original order. In particular, an infinite execution with a silent tail has
the same finite trace as a finite prefix. Both finite-trace inclusion and all-trace inclusion
compare automata over a common external action type, without requiring equal state types.

Determinism requires one start state and at most one move target per source state and finite
visible word. Finite invisible nondeterminism requires finitely many starts and finitely many
such targets. Being a forest instead requires exactly one finite execution per end state,
including its intermediate states and internal actions.

## References

* Nancy Lynch and Frits Vaandrager, *Forward and backward simulations, Part I: Untimed systems*,
  Information and Computation 121(2), 214–233, 1995, §§2.1 (automata, traces and moves) and
  2.2 (determinism, finite invisible nondeterminism and forests).
  [Author version](https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS

/-- **Untimed automaton** (Lynch and Vaandrager, §2.1). A CSLib `εNA` over the state type
`State` and external action type `Action`, with a nonempty start set. Its transitions are
triples of source state, label and target state. The label `none` is the unique internal action
$\tau$; `some a` is the external action $a$. An action need not label any step, and there is no
input-enablement or fairness condition. -/
structure UntimedAutomaton (State Action : Type*) extends Automata.εNA State Action where
  /-- There is at least one start state. -/
  start_nonempty : start.Nonempty

namespace UntimedAutomaton

variable {State State' Action : Type*} (A : UntimedAutomaton State Action)

/-- **Move** (Lynch and Vaandrager, §2.1). There is a finite execution fragment from `s` to `t`
whose list of actions, with every `none` deleted, is `β`. The fragment need not start at a
start state. An empty `β` allows any finite number of internal steps, including zero when `s = t`.
For a single action `a : Option Action`, `a.toList` is the corresponding word $\hat a$. -/
def Move (s : State) (β : List Action) (t : State) : Prop :=
  A.toLTS.SMTr s (β.map some) t

/-- **Moves witnessed by finite fragments.** A move along `β` is equivalent to an unsaturated
multistep transition whose label list reduces to `β` after deleting all internal actions. -/
theorem move_iff_exists_mTr {s t : State} {β : List Action} :
    A.Move s β t ↔ ∃ labels : List (Option Action),
      labels.reduceOption = β ∧ A.toLTS.MTr s labels t := by
  have hvisible : ∀ label ∈ β.map some, label ≠ (HasTau.τ : Option Action) := by
    simp only [List.mem_map]
    rintro _ ⟨a, _, rfl⟩
    exact Option.some_ne_none a
  rw [Move, sMTr_iff_exists_mTr_filter hvisible]
  simp only [Automata.εNA.filter_ne_τ_eq_map_some,
    List.map_inj_right (fun _ _ => Option.some_inj.mp)]

/-- **Finite traces** (Lynch and Vaandrager, §2.1). The language of the underlying `εNA` with
all states accepting. These are exactly the visible words of finite executions from start
states, including `[]` from a zero-step execution. Any finite trace of an infinite execution
is already realized by a finite prefix. -/
def finiteTraces : Language Action :=
  Automata.Acceptor.language
    ({ toεNA := A.toεNA, accept := Set.univ } : Automata.εNA.FinAcc State Action)

/-- **Finite traces witnessed by executions.** A word belongs to `A.finiteTraces` exactly when
some finite execution from a start state has that visible word, regardless of its endpoint. -/
theorem mem_finiteTraces_iff {β : List Action} :
    β ∈ A.finiteTraces ↔ ∃ s ∈ A.start, ∃ t, ∃ labels : List (Option Action),
      labels.reduceOption = β ∧ A.toLTS.MTr s labels t := by
  simp only [finiteTraces, Automata.εNA.FinAcc.mem_language_iff, Set.mem_univ, true_and]

/-- **Trace of an infinite action sequence** (Lynch and Vaandrager, §2.1). A finite trace
`.inl β` is the visible word of a prefix after which every action is internal; the prefix
can have length zero. For an infinite trace `.inr β`, a strictly increasing index sequence
lists exactly the positions of the external actions, with `some (β i)` at the `i`-th such
position. Thus internal actions are deleted without reordering or dropping external ones. -/
def OmegaTrace (labels : ωSequence (Option Action)) : List Action ⊕ ωSequence Action → Prop
  | .inl β => ∃ n : ℕ, (∀ i ≥ n, labels i = none) ∧ (labels.extract 0 n).reduceOption = β
  | .inr β => ∃ index : ℕ → ℕ, StrictMono index ∧ (∀ i, labels (index i) = some (β i)) ∧
      ∀ j, labels j ≠ none → j ∈ Set.range index

/-- **All traces** (Lynch and Vaandrager, §2.1). A finite word belongs when it is a finite
trace, and an infinite word belongs when it is the visible trace of a CSLib infinite run
starting in `A.start`. Infinite executions with finitely many external actions contribute
only the finite trace of a prefix, not an infinite word. -/
def traces : Set (List Action ⊕ ωSequence Action) :=
  { β | match β with
    | .inl xs => xs ∈ A.finiteTraces
    | .inr _ => ∃ (ss : ωSequence State) (labels : ωSequence (Option Action)),
        Nonempty (A.toNA.Run labels ss) ∧ OmegaTrace labels β }

/-- **Traces of infinite executions.** An infinite run contributes its visible trace to
`A.traces`, even when only finitely many actions are external. In that case its prefix through
the last external action (or the zero-step prefix) has the same trace. -/
theorem omegaTrace_mem_traces {ss : ωSequence State} {labels : ωSequence (Option Action)}
    {β : List Action ⊕ ωSequence Action} (run : A.toNA.Run labels ss)
    (htrace : OmegaTrace labels β) : β ∈ A.traces := by
  cases β with
  | inl xs =>
      obtain ⟨n, _, hxs⟩ := htrace
      exact A.mem_finiteTraces_iff.mpr
        ⟨ss 0, run.start, ss n, labels.extract 0 n, hxs, run.trans.extract_mTr (Nat.zero_le n)⟩
  | inr xs => exact ⟨ss, labels, ⟨run⟩, htrace⟩

/-- **Finite-trace inclusion** $A \le_{\ast T} B$ (Lynch and Vaandrager, §2.1). Every finite
visible trace of `A` is one of `B`, using the language order. The state types may differ;
external actions are compared in the common type `Action`. -/
def FiniteTraceLE (B : UntimedAutomaton State' Action) : Prop :=
  A.finiteTraces ≤ B.finiteTraces

/-- **Trace inclusion** $A \le_T B$ (Lynch and Vaandrager, §2.1). Every finite or infinite
visible trace of `A` is one of `B`. The state types may differ; external actions are compared
in the common type `Action`. -/
def TraceLE (B : UntimedAutomaton State' Action) : Prop :=
  A.traces ⊆ B.traces

/-- **Determinism** (Lynch and Vaandrager, §2.2). There is exactly one start state (nonemptiness
is part of the automaton), and each state `s` and finite visible word `β`, including `[]`, have
at most one move target. This is uniqueness of targets, not uniqueness of fragments. -/
def Deterministic : Prop :=
  A.start.Subsingleton ∧ ∀ s β, ({ t | A.Move s β t } : Set State).Subsingleton

/-- **Finite invisible nondeterminism** (Lynch and Vaandrager, §2.2). The start set is finite,
and for every state `s` and finite visible word `β`, including `[]`, the possible move targets
form a finite set. Neither the state space nor the set of witnessing fragments has to be finite. -/
def FiniteInvisibleNondeterminism : Prop :=
  A.start.Finite ∧ ∀ s β, ({ t | A.Move s β t } : Set State).Finite

/-- **Forest** (Lynch and Vaandrager, §2.2). For every state `t`, there is exactly one triple
of initial state, complete action list, and complete state list forming a finite execution
ending at `t`. Every state must be reachable. Two executions can be different even when
both their traces and their complete action lists agree. -/
def IsForest : Prop :=
  ∀ t, ∃! e : State × List (Option Action) × List State,
    e.1 ∈ A.start ∧ A.toLTS.Execution e.1 e.2.1 t e.2.2

end UntimedAutomaton

end Cslib.LTS

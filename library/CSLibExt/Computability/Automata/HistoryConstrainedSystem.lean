/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import CSLibExt.Computability.Automata.PDA.Basic
public import MathlibExt.TheoryOfComputation.CounterNetsDefs

/-!
# History-constrained systems

The initial state and the guards belong to the system. Acceptance is supplied separately,
so a transition system need not have any acceptance condition. For example, `finalStates F`
checks only the last state, whereas a general condition can inspect the entire run.

## References

* [Kuijer, Purser, Sinclair-Banks and Totzke, *History-Constrained Systems*
  (arXiv:2602.18143v2, §§2 and 6) (not read; unverified)][kuijer2026history].
-/

@[expose] public section

namespace Cslib.Automata

/-- **History-constrained system.** Over a finite alphabet `α`, a labelled transition system
with one initial state and a language for each transition. A run tests that language on the
word read *before* the transition. The state type `Q` need not be finite. Determinism is
`A.toLTS.Deterministic`: it concerns the underlying transitions, not the guards.

Source: [Kuijer, Purser, Sinclair-Banks and Totzke, *History-Constrained Systems*
(arXiv:2602.18143v2, §2) (not read; unverified)][kuijer2026history]. -/
structure HistoryConstrainedSystem (Q α : Type*) [Finite α] extends LTS Q α where
  /-- Initial state. -/
  initial : Q
  /-- The guard is indexed only by actual transitions. -/
  guard : ∀ (q : Q) (a : α) (r : Q), Tr q a r → Language α

namespace HistoryConstrainedSystem

variable {Q α : Type*} [Finite α] (A : HistoryConstrainedSystem Q α)

/-- A run on `w` has one more state than letters. It starts at the initial state, and for
zero-based letter `i` the transition from state `i` to state `i + 1` must exist and admit
the first `i` letters of `w` as its history.

Source: [Kuijer, Purser, Sinclair-Banks and Totzke, *History-Constrained Systems*
(arXiv:2602.18143v2, §2) (not read; unverified)][kuijer2026history]. -/
def IsRun (w : List α) (s : Fin (w.length + 1) → Q) : Prop :=
  s 0 = A.initial ∧ ∀ i : Fin w.length,
    ∃ h : A.Tr (s i.castSucc) (w.get i) (s i.succ),
      w.take i.val ∈ A.guard (s i.castSucc) (w.get i) (s i.succ) h

/-- A finite-word acceptance condition tests the input and the corresponding state sequence. -/
abbrev Acceptance (Q α : Type*) := (w : List α) → (Fin (w.length + 1) → Q) → Prop

/-- Acceptance by membership of the last state in `F`, including the initial state on `[]`. -/
def finalStates (F : Set Q) : Acceptance Q α := fun w s => s (Fin.last w.length) ∈ F

/-- An accepting run obeys all guards and satisfies the underlying automaton's condition. -/
def IsAccepting (accept : Acceptance Q α) (w : List α) (s : Fin (w.length + 1) → Q) : Prop :=
  A.IsRun w s ∧ accept w s

/-- The language consists of the words with at least one accepting run. -/
def language (accept : Acceptance Q α) : Language α :=
  {w | ∃ s, A.IsAccepting accept w s}

/-- The emptiness problem asks whether the accepted language is empty. -/
def IsEmpty (accept : Acceptance Q α) : Prop := A.language accept = 0

/-- Membership in `X[Y]`: `X` specifies the underlying automata, including their acceptance
condition, and `Y` specifies the languages presented by the allowed guard automata. Each
transition may use a different witness for `Y`. For example, `Language.IsRegular` asks for a
finite DFA presenting the guard.

Source: [Kuijer, Purser, Sinclair-Banks and Totzke, *History-Constrained Systems*
(arXiv:2602.18143v2, §2) (not read; unverified)][kuijer2026history]. -/
def InClass (X : LTS Q α → Q → Acceptance Q α → Prop) (Y : Language α → Prop)
    (accept : Acceptance Q α) : Prop :=
  X A.toLTS A.initial accept ∧ ∀ q a r h, Y (A.guard q a r h)

/-- The single-start NFA choice for `X`: finite control and acceptance by final state.
The transition relation and the choice of initial state are unrestricted. -/
def nfa : LTS Q α → Q → Acceptance Q α → Prop :=
  fun _ _ accept => Finite Q ∧ ∃ F : Set Q, accept = finalStates F

/-- The deterministic finite-state choice for `X`. As for `LTS.Deterministic`, there is
at most one successor per state and letter; a missing transition blocks the run. -/
def dfa (U : LTS Q α) (q : Q) (accept : Acceptance Q α) : Prop :=
  nfa U q accept ∧ U.Deterministic

/-- A pushdown guard is presented by a finitely supported PDA accepting by empty stack. -/
def IsPushdownGuard (L : Language α) : Prop :=
  ∃ (S Γ : Type) (M : PDA α S Γ), M.FinitelySupported ∧ M.accepts = L

/-- A Reach-1-DVASS guard is presented by a deterministic one-counter net. The counter
starts at zero, stays nonnegative and cannot be tested by a transition. Besides the net's
usual final-state test, the last counter value must be zero.

Source: [Kuijer, Purser, Sinclair-Banks and Totzke, *History-Constrained Systems*
(arXiv:2602.18143v2, §6) (not read; unverified)][kuijer2026history]. -/
def IsReachOneDVASSGuard (L : Language α) : Prop :=
  ∃ (S : Type) (_ : Finite S) (M : CounterNetsWanted.CounterNet α S 1),
    M.IsDeterministic ∧
      L = {w | ∃ cs, M.IsAccepting w cs ∧ ∃ q, cs.getLast? = some (q, 0)}

end HistoryConstrainedSystem

end Cslib.Automata

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.SingleTape.FoldedTape
public import Mathlib.Computability.Language
public import Mathlib.Computability.StateTransition

/-!
# Deterministic Turing machines with a right-infinite tape

We use `FoldedTape.HalfCfg` for the state, head position and tape. Its ordinary step would
leave the head at zero on a left move there. Instead we give that instruction no successor
and require a successor at every configuration reachable on any input.
-/

@[expose] public section

namespace Cslib.Turing

open _root_.Turing (Dir)
open SingleTapeTM.FoldedTape (HalfCfg)

variable {Q Γ : Type}

/-- **Initial configuration.** Start in state `q₀` at cell zero. Cell `i` holds the letter
at zero-based index `i` of `w`, or `blank` past the end of the word. -/
def RightInfiniteTM.initial (q₀ : Q) (blank : Γ) (w : List Γ) : HalfCfg Q Γ :=
  ⟨q₀, 0, fun i ↦ w[i]?.getD blank⟩

/-- **On-tape step.** The state and scanned symbol determine the new state, the symbol
written under the old head and a move by one cell. The result is `none` precisely for a
left move from zero. -/
def RightInfiniteTM.step (δ : Q → Γ → Q × Γ × Dir) (c : HalfCfg Q Γ) : Option (HalfCfg Q Γ) :=
  c.step fun q a ↦
    let (p, b, d) := δ q a
    if c.pos = 0 ∧ d = .left then none else some (p, b, some d)

/-- **Deterministic Turing machine with a right-infinite tape.** The states `Q` and tape
alphabet `Γ` are finite. The transition table must prescribe a legal move after any finite
number of on-tape steps from any input, including zero steps and visits to accepting states.

Source: [J. Pérez, P. Barceló and J. Marinkovic, *Attention is Turing Complete* (§2, pp. 4–5,
and Appendix B, proof of Lemma 10, p. 30)][perez2021attention] (not read; unverified). -/
structure RightInfiniteTM (Q Γ : Type) [Finite Q] [Finite Γ] where
  /-- Initial state. -/
  start : Q
  /-- Symbol filling the cells beyond the input. -/
  blank : Γ
  /-- Accepting states. -/
  accept : Set Q
  /-- Total transition table: next state, symbol to write and direction (left or right). -/
  δ : Q → Γ → Q × Γ × Dir
  /-- No input run ever asks to move left from cell zero. -/
  onTape : ∀ (w : List Γ) (c : HalfCfg Q Γ),
    StateTransition.Reaches (RightInfiniteTM.step δ) (RightInfiniteTM.initial start blank w) c →
      (RightInfiniteTM.step δ c).isSome

/-- **Language accepted by a deterministic Turing machine with a right-infinite tape.**
For finite states `Q` and alphabet `Γ`, start in `M.start` at cell zero with the word followed
by blanks. The total table reads the state and scanned letter, changes state, writes at the
scanned cell and moves one cell left or right. No run on any input may move left from zero.
A word over `Γ`, possibly empty, belongs to the language exactly if some finite number of
steps, possibly zero, brings the machine to a state in `M.accept`.

Source: [J. Pérez, P. Barceló and J. Marinkovic, *Attention is Turing Complete* (§2, pp. 4–5,
and Appendix B, proof of Lemma 10, p. 30)][perez2021attention] (not read; unverified). -/
def RightInfiniteTM.accepts [Finite Q] [Finite Γ] (M : RightInfiniteTM Q Γ) : Language Γ :=
  {w | ∃ c, StateTransition.Reaches (step M.δ) (initial M.start M.blank w) c ∧ c.state ∈ M.accept}

end Cslib.Turing

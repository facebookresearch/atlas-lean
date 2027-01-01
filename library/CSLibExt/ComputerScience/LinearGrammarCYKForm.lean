/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar

@[expose] public section

namespace Cslib.ComputerScience.LinearGrammarCYKForm

/-- **One indexed scan step for linear-grammar normalization.** A state $(R,c,k,P)$ holds
the unread productions, an optional cursor, the next fresh index, and the output list.
An idle cursor opens the next rule $A\to w$ at $(A,\varnothing,w)$; if no rule remains,
the state is unchanged. A cursor $(A,b,w)$ scans the remaining word $w$ with optional
base $b$. Write $Y_k$ and $D_k$ for the lexical and chain names at index $k$.

Before a base is seen, a final letter $a$ emits $A\to a$. A letter $a$ immediately
followed by a final nonterminal $B$ emits $A\to Y_k B$ and finishes the rule. Any other
nonfinal letter $a$ emits $A\to Y_k D_k$ and continues at $D_k$. Reading a nonterminal
$B$ sets the base to $B$. With base $B$, reading a nonfinal letter $a$ emits
$D_k\to B Y_k$ and makes $D_k$ the base; a final letter emits $A\to B Y_k$ and finishes
the rule. Each use of $Y_k$ also emits $Y_k\to a$ and advances the index by one.

An exhausted cursor emits $A\to B$ if its base is $B$, then closes. An exhausted cursor
without a base, or a cursor encountering a second nonterminal, closes without emitting
a rule. Output is prepended, so no step traverses the accumulated productions. -/
def normalizationStep {T : Type*} {N : Type*} :
    let Q := N ⊕ (Bool × ℕ)
    let S := List (ContextFreeRule T N) × Option (Q × Option Q × List (Symbol T N)) ×
      ℕ × List (ContextFreeRule T Q)
    S → S :=
  fun (rs, cursor, k, out) =>
    match cursor with
    | none =>
      match rs with
      | [] => ([], none, k, out)
      | r :: tail => (tail, some (.inl r.input, none, r.output), k, out)
    | some (p, base, rhs) =>
      match rhs with
      | [] =>
        match base with
        | none => (rs, none, k, out)
        | some b => (rs, none, k, ⟨p, [.nonterminal b]⟩ :: out)
      | .nonterminal b :: rest =>
        match base with
        | none => (rs, some (p, some (.inl b), rest), k, out)
        | some _ => (rs, none, k, out)
      | .terminal a :: rest =>
        let y : N ⊕ (Bool × ℕ) := .inr (true, k)
        let d : N ⊕ (Bool × ℕ) := .inr (false, k)
        let leaf : ContextFreeRule T (N ⊕ (Bool × ℕ)) := ⟨y, [.terminal a]⟩
        match base, rest with
        | none, [] => (rs, none, k, ⟨p, [.terminal a]⟩ :: out)
        | none, [.nonterminal b] =>
          (rs, none, k + 1,
            ⟨p, [.nonterminal y, .nonterminal (.inl b)]⟩ :: leaf :: out)
        | none, _ :: _ =>
          (rs, some (d, none, rest), k + 1,
            ⟨p, [.nonterminal y, .nonterminal d]⟩ :: leaf :: out)
        | some b, [] =>
          (rs, none, k + 1,
            ⟨p, [.nonterminal b, .nonterminal y]⟩ :: leaf :: out)
        | some b, _ :: _ =>
          (rs, some (p, some d, rest), k + 1,
            ⟨d, [.nonterminal b, .nonterminal y]⟩ :: leaf :: out)

end Cslib.ComputerScience.LinearGrammarCYKForm

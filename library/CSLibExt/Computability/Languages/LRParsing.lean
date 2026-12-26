/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Prod.TProd
public import Mathlib.Data.Stream.Defs
public import Mathlib.Computability.ContextFreeGrammar

/-!
# LR(1) automata with semantic actions and their safety conditions

This module sets up the objects of Jourdan, Pottier and Leroy's validation of LR(1) parsers:
context-free grammars whose productions carry semantic actions, derivations that produce semantic
values, LR(1) automata given by an action table and a goto table, the fuelled pushdown interpreter
that runs such an automaton on an infinite stream of tokens, and the conditions that their safety
validator checks.

The interpreter returns a parse result (`ParseResult`) or `none`, which records an internal error:
the stack does not have the shape that the automaton's tables require. Sets of states in the
annotations of an automaton are finite sets of states.

The source lets an automaton take an action without examining the next token when all the entries
of its row of the action table agree (§2.4, Remark 1) (not read; unverified). That convention
decides only whether the next token is examined, which does not change the result of the
interpreter on a stream; the interpreter here always reads the action at the next token.

## References

* [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers* (§2, §3.1,
  §3.2) (not read; unverified)][jourdan2012validating]
-/

@[expose] public section

namespace Cslib.Language.LRParsing

/-- **Context-free grammars with semantic actions.** A grammar over the terminals $T$ and the
nonterminals $N$, with productions indexed by $P$, consists of

* a start symbol $S \in N$;
* for each production $p$, a left-hand side $\mathrm{lhs}(p) \in N$ and a right-hand side
  $\mathrm{rhs}(p)$, a word over the symbols $T \cup N$;
* for each symbol $X$, a type $[\![X]\!]$ of semantic values;
* for each production $p$ with $\mathrm{lhs}(p) = A$ and $\mathrm{rhs}(p) = X_1 \cdots X_n$, a
  semantic action $f_p : [\![X_1]\!] \times \cdots \times [\![X_n]\!] \to [\![A]\!]$.

The source fixes finite alphabets of terminals, nonterminals and productions; no finiteness is
assumed here.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.1, §2.2) (not read; unverified)][jourdan2012validating]. -/
structure Grammar (T N P : Type) where
  /-- The start symbol. -/
  start : N
  /-- The left-hand side of each production. -/
  lhs : P → N
  /-- The right-hand side of each production. -/
  rhs : P → List (Symbol T N)
  /-- The type of semantic values of each symbol. -/
  Sem : Symbol T N → Type
  /-- The semantic action of each production, from tuples of values of its right-hand side to
  values of its left-hand side. -/
  action : (p : P) → List.TProd Sem (rhs p) → Sem (.nonterminal (lhs p))

variable {T N P Q : Type}

namespace Grammar

/-- **Tokens.** A token of a grammar is a pair $(a, v)$ of a terminal $a$ and a semantic value
$v \in [\![a]\!]$.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.2) (not read; unverified)][jourdan2012validating]. -/
abbrev Token (g : Grammar T N P) : Type := Σ a : T, g.Sem (.terminal a)

mutual

/-- **Derivations producing semantic values.** $X \xrightarrow{v} w$: the symbol $X$ derives the
word of tokens $w$, producing the semantic value $v \in [\![X]\!]$. It is the least relation such
that

* a terminal $a$ derives the one-token word $(a, v)$, producing $v$;
* if $p$ is a production with $\mathrm{lhs}(p) = A$, $\mathrm{rhs}(p) = X_1 \cdots X_n$ and
  semantic action $f_p$, and $X_i \xrightarrow{v_i} w_i$ for each $i$ (`DerivesWord`), then $A$
  derives $w_1 \cdots w_n$, producing $f_p(v_1, \ldots, v_n)$.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.3) (not read; unverified)][jourdan2012validating]. -/
inductive Derives (g : Grammar T N P) : (X : Symbol T N) → List g.Token → g.Sem X → Prop
  /-- A terminal derives the one-token word made of itself and its value. -/
  | terminal (a : T) (v : g.Sem (.terminal a)) : g.Derives (.terminal a) [⟨a, v⟩] v
  /-- A production applies its semantic action to the values derived by its right-hand side. -/
  | production (p : P) {w : List g.Token} {vs : List.TProd g.Sem (g.rhs p)} :
      g.DerivesWord (g.rhs p) w vs → g.Derives (.nonterminal (g.lhs p)) w (g.action p vs)

/-- **Derivations from words of symbols.** For a word of symbols $X_1 \cdots X_n$, a word of
tokens $w$ and a tuple of values $(v_1, \ldots, v_n)$, the relation holds when
$w = w_1 \cdots w_n$ with $X_i \xrightarrow{v_i} w_i$ (`Derives`) for each $i$.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.3) (not read; unverified)][jourdan2012validating]. -/
inductive DerivesWord (g : Grammar T N P) :
    (α : List (Symbol T N)) → List g.Token → List.TProd g.Sem α → Prop
  /-- The empty word of symbols derives the empty word of tokens. -/
  | nil : g.DerivesWord [] [] PUnit.unit
  /-- A nonempty word of symbols derives the concatenation of what its symbols derive. -/
  | cons {X : Symbol T N} {α : List (Symbol T N)} {w₁ w₂ : List g.Token} {v : g.Sem X}
      {vs : List.TProd g.Sem α} :
      g.Derives X w₁ v → g.DerivesWord α w₂ vs → g.DerivesWord (X :: α) (w₁ ++ w₂) (v, vs)

end

end Grammar

/-- **Actions of an LR(1) automaton.** An entry of the action table, with non-initial states in
$Q$ and productions indexed by $P$: shift and enter the state $q$, reduce by the production $p$,
accept, or reject.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.4) (not read; unverified)][jourdan2012validating]. -/
inductive Action (Q P : Type) where
  /-- Consume the next token and enter the non-initial state `q`. -/
  | shift (q : Q)
  /-- Reduce by the production `p`. -/
  | reduce (p : P)
  /-- Accept the input read so far. -/
  | accept
  /-- Reject the input. -/
  | reject
  deriving DecidableEq

/-- **LR(1) automata with safety annotations.** An automaton for a grammar $G$ has the states
$\mathrm{init}$ (written `none`) and the non-initial states $q \in Q$ (written `some q`), and
consists of

* an action table, giving an action for each state $\sigma$ and terminal $a$;
* a goto table, a partial map from a state $\sigma$ and a nonterminal $A$ to a non-initial state;
* the incoming symbol $\mathrm{incoming}(q)$ of each non-initial state $q$, such that a shift on
  $a$ enters a state whose incoming symbol is $a$, and a goto on $A$ enters a state whose incoming
  symbol is $A$;
* for each non-initial state $q$, the annotations $\mathrm{pastSymbols}(q)$, a word of symbols,
  and $\mathrm{pastStates}(q)$, a sequence of finite sets of states, both read from the bottom of
  the stack towards its top, that the safety validator checks.

The source's set of states is finite; here $Q$ may be any type, and the sets of states in the
annotations are finite sets.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.4, §3.2) (not read; unverified)][jourdan2012validating]. -/
structure Automaton (g : Grammar T N P) (Q : Type) where
  /-- The action table. -/
  action : Option Q → T → Action Q P
  /-- The goto table. -/
  goto : Option Q → N → Option Q
  /-- The incoming symbol of each non-initial state. -/
  incoming : Q → Symbol T N
  /-- A shift on the terminal `a` enters a state whose incoming symbol is `a`. -/
  incoming_shift {σ : Option Q} {a : T} {q : Q} :
    action σ a = .shift q → incoming q = .terminal a
  /-- A goto on the nonterminal `A` enters a state whose incoming symbol is `A`. -/
  incoming_goto {σ : Option Q} {A : N} {q : Q} : goto σ A = some q → incoming q = .nonterminal A
  /-- The symbols annotation of each non-initial state. -/
  pastSymbols : Q → List (Symbol T N)
  /-- The states annotation of each non-initial state. -/
  pastStates : Q → List (Finset (Option Q))

/-- **Results of the LR(1) interpreter.** The interpreter runs out of fuel, rejects its input, or
parses a prefix of its input, producing a semantic value $v \in [\![S]\!]$ of the start symbol $S$
and leaving the rest $\omega'$ of the stream.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.5) (not read; unverified)][jourdan2012validating]. -/
inductive ParseResult (g : Grammar T N P) where
  /-- The interpreter ran out of fuel. -/
  | outOfFuel
  /-- The input is rejected. -/
  | reject
  /-- A prefix of the input is parsed with value `v`, and `rest` remains. -/
  | parsed (v : g.Sem (.nonterminal g.start)) (rest : Stream' g.Token)

namespace Automaton

variable {g : Grammar T N P}

/-- **Stack cells.** A cell of the stack of the interpreter is a pair $(q, v)$ of a non-initial
state $q$ and a semantic value $v \in [\![\mathrm{incoming}(q)]\!]$.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.5) (not read; unverified)][jourdan2012validating]. -/
abbrev Cell (A : Automaton g Q) : Type := Σ q : Q, g.Sem (A.incoming q)

/-- **The current state.** For a stack $s$, listed from its bottom to its top, the current state
is the state of the top cell, or $\mathrm{init}$ (`none`) when $s$ is empty.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.5) (not read; unverified)][jourdan2012validating]. -/
def currentState (A : Automaton g Q) (s : List A.Cell) : Option Q :=
  s.getLast?.map Sigma.fst

/-- **Reading the values of cells.** For a word of symbols $X_1 \cdots X_n$ and cells
$(q_1, v_1), \ldots, (q_m, v_m)$, the result is the tuple $(v_1, \ldots, v_n)$ when $m = n$ and
$\mathrm{incoming}(q_i) = X_i$ for each $i$, and `none` otherwise.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.5) (not read; unverified)][jourdan2012validating]. -/
def values [DecidableEq T] [DecidableEq N] (A : Automaton g Q) :
    (α : List (Symbol T N)) → List A.Cell → Option (List.TProd g.Sem α)
  | [], [] => some PUnit.unit
  | X :: α, c :: cs =>
    if h : A.incoming c.1 = X then
      (A.values α cs).map fun vs => (cast (congrArg g.Sem h) c.2, vs)
    else none
  | _, _ => none

/-- **The main loop of the LR(1) interpreter.** `A.run n s ω` runs the automaton with fuel $n$
from the stack $s$, listed from its bottom to its top, on the stream of tokens $\omega$. With no
fuel left it returns `outOfFuel`. Otherwise it reads the action at the current state $\sigma$ and
the terminal $a$ of the next token $(a, v)$, spends one unit of fuel, and

* on $\mathrm{shift}(q)$, consumes the token and pushes the cell $(q, v)$;
* on $\mathrm{reduce}(p)$ with $\mathrm{lhs}(p) = A$, $\mathrm{rhs}(p) = X_1 \cdots X_n$ and
  semantic action $f_p$, pops $n$ cells $(q_1, v_1), \ldots, (q_n, v_n)$, checks that
  $\mathrm{incoming}(q_i) = X_i$ for each $i$, and pushes the cell $(q', f_p(v_1, \ldots, v_n))$,
  where $q'$ is the goto entry at the state reached after popping and $A$;
* on $\mathrm{accept}$, pops one cell $(q, v)$, checks that $\mathrm{incoming}(q)$ is the start
  symbol $S$ of the grammar and that the stack is then empty, and returns
  $\mathrm{parsed}(v, \omega)$ without consuming the next token;
* on $\mathrm{reject}$, returns `reject`.

It returns `none`, an internal error, when the stack has too few cells for a pop, an incoming
symbol check fails, the goto entry is undefined, or the stack is not empty after accepting.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.5) (not read; unverified)][jourdan2012validating]. -/
def run [DecidableEq T] [DecidableEq N] (A : Automaton g Q) :
    ℕ → List A.Cell → Stream' g.Token → Option (ParseResult g)
  | 0, _, _ => some .outOfFuel
  | n + 1, s, ω =>
    match h : A.action (A.currentState s) ω.head.1 with
    | .shift q =>
      A.run n (s ++ [⟨q, cast (congrArg g.Sem (A.incoming_shift h).symm) ω.head.2⟩]) ω.tail
    | .reduce p =>
      if (g.rhs p).length ≤ s.length then
        match A.values (g.rhs p) (s.drop (s.length - (g.rhs p).length)) with
        | none => none
        | some vs =>
          match hq : A.goto (A.currentState (s.take (s.length - (g.rhs p).length))) (g.lhs p) with
          | none => none
          | some q =>
            A.run n (s.take (s.length - (g.rhs p).length) ++
              [⟨q, cast (congrArg g.Sem (A.incoming_goto hq).symm) (g.action p vs)⟩]) ω
      else none
    | .accept =>
      match s with
      | [c] =>
        if hc : A.incoming c.1 = .nonterminal g.start then
          some (.parsed (cast (congrArg g.Sem hc) c.2) ω)
        else none
      | _ => none
    | .reject => some .reject

/-- **The LR(1) interpreter.** $\mathrm{parse}(\omega, n)$ runs the automaton with fuel $n$ on the
stream of tokens $\omega$, from the empty stack (`run`). Its result is `none`, an internal error,
or a parse result: out of fuel, reject, or $\mathrm{parsed}(v, \omega')$.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§2.5) (not read; unverified)][jourdan2012validating]. -/
def parse [DecidableEq T] [DecidableEq N] (A : Automaton g Q) (ω : Stream' g.Token) (n : ℕ) :
    Option (ParseResult g) :=
  A.run n [] ω

/-- **Symbols at the top of the stack.** For a non-initial state $q$, the word
$\mathrm{pastSymbols}(q)\,\mathrm{incoming}(q)$; for $\mathrm{init}$, the empty word, which is the
word of incoming symbols of the empty stack.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§3.2)][jourdan2012validating]. -/
def topSymbols (A : Automaton g Q) : Option Q → List (Symbol T N)
  | none => []
  | some q => A.pastSymbols q ++ [A.incoming q]

/-- **States at the top of the stack.** For a non-initial state $q$, the sequence
$\mathrm{pastStates}(q)\,\{q\}$; for $\mathrm{init}$, the one-term sequence $\{\mathrm{init}\}$,
which is the sequence of singleton sets of states of the empty stack.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§3.2)][jourdan2012validating]. -/
def topStates (A : Automaton g Q) : Option Q → List (Finset (Option Q))
  | none => [{none}]
  | some q => A.pastStates q ++ [{some q}]

end Automaton

/-- **Suffixes of sequences of sets, up to superset.** The sequence of sets
$\Sigma_m \cdots \Sigma_1$ is a suffix of $\Sigma'_n \cdots \Sigma'_1$ up to superset when
$m \le n$ and $\Sigma_i \supseteq \Sigma'_i$ for every $i \le m$, the terms being counted from
the right. This is not a literal suffix: a term of the first sequence may be a larger set than the
corresponding term of the second, so that, for example, for distinct elements $a$ and $b$ the
one-term sequence $\{a, b\}$ is a suffix of the one-term sequence $\{a\}$ up to superset.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§3.2)][jourdan2012validating]. -/
def IsSupersetSuffix {α : Type} (l₁ l₂ : List (Finset α)) : Prop :=
  l₁.length ≤ l₂.length ∧ ∀ p ∈ l₁.reverse.zip l₂.reverse, p.2 ⊆ p.1

instance instDecidableIsSupersetSuffix {α : Type} [DecidableEq α] (l₁ l₂ : List (Finset α)) :
    Decidable (IsSupersetSuffix l₁ l₂) := by
  unfold IsSupersetSuffix
  infer_instance

namespace Automaton

variable {g : Grammar T N P}

/-- **The conditions checked by the safety validator.** An automaton passes the safety validator
when

1. for every transition from a state $\sigma$ to a non-initial state $q$ (a shift entry of the
   action table or a defined entry of the goto table), $\mathrm{pastSymbols}(q)$ is a suffix of
   $\mathrm{pastSymbols}(\sigma)\,\mathrm{incoming}(\sigma)$ and $\mathrm{pastStates}(q)$ is a
   suffix of $\mathrm{pastStates}(\sigma)\,\{\sigma\}$ up to superset (`IsSupersetSuffix`): it is
   not longer, and each of its terms, counted from the right, contains the corresponding term of
   $\mathrm{pastStates}(\sigma)\,\{\sigma\}$; a literal suffix is not required;
2. for every state $\sigma$ with a reduce action by a production $p$ with
   $\mathrm{lhs}(p) = A$ and $\mathrm{rhs}(p) = \alpha$ of length $k$, the word $\alpha$ is a
   suffix of $\mathrm{pastSymbols}(\sigma)\,\mathrm{incoming}(\sigma)$ and, writing
   $\mathrm{pastStates}(\sigma)\,\{\sigma\} = \Sigma_n \cdots \Sigma_0$ and taking $\Sigma_k$ to be
   the set of all states when $k > n$, the goto table is defined at $(\sigma', A)$ for every
   $\sigma' \in \Sigma_k$;
3. every state with an accept action is a non-initial state $q$ whose incoming symbol is the start
   symbol $S$ of the grammar and with $\mathrm{pastStates}(q) = \{\mathrm{init}\}$.

For $\sigma = \mathrm{init}$, the word $\mathrm{pastSymbols}(\sigma)\,\mathrm{incoming}(\sigma)$ is
read as the empty word and the sequence $\mathrm{pastStates}(\sigma)\,\{\sigma\}$ as the one-term
sequence $\{\mathrm{init}\}$ (`topSymbols`, `topStates`). The conditions depend on the action table
only through the actions present at each state, not on the terminal that selects them.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§3.2)][jourdan2012validating]. -/
def SafetyConditions (A : Automaton g Q) : Prop :=
  (∀ σ a q, A.action σ a = .shift q →
    A.pastSymbols q <:+ A.topSymbols σ ∧ IsSupersetSuffix (A.pastStates q) (A.topStates σ)) ∧
  (∀ σ X q, A.goto σ X = some q →
    A.pastSymbols q <:+ A.topSymbols σ ∧ IsSupersetSuffix (A.pastStates q) (A.topStates σ)) ∧
  (∀ σ a p, A.action σ a = .reduce p →
    g.rhs p <:+ A.topSymbols σ ∧
      ∀ σ', (∀ t ∈ (A.topStates σ).reverse[(g.rhs p).length]?, σ' ∈ t) →
        (A.goto σ' (g.lhs p)).isSome) ∧
  (∀ σ a, A.action σ a = .accept →
    ∃ q, σ = some q ∧ A.incoming q = .nonterminal g.start ∧ A.pastStates q = [{none}])

/-- **The safety conditions are decidable** for finite alphabets of terminals, nonterminals and
states with decidable equality.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers*
(§3.2)][jourdan2012validating], where every alphabet, productions included, is finite. -/
instance instDecidableSafetyConditions [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
    [Fintype Q] [DecidableEq Q] (A : Automaton g Q) : Decidable A.SafetyConditions := by
  have hs (x : Action Q P) (C : Q → Prop) [DecidablePred C] :
      Decidable (∀ q, x = .shift q → C q) :=
    match x with
    | .shift q₀ => decidable_of_iff (C q₀) ⟨fun h q hq => by cases hq; exact h, fun h => h q₀ rfl⟩
    | .reduce _ | .accept | .reject => isTrue fun _ h => by cases h
  have hr (x : Action Q P) (C : P → Prop) [DecidablePred C] :
      Decidable (∀ p, x = .reduce p → C p) :=
    match x with
    | .reduce p₀ => decidable_of_iff (C p₀) ⟨fun h p hp => by cases hp; exact h, fun h => h p₀ rfl⟩
    | .shift _ | .accept | .reject => isTrue fun _ h => by cases h
  have ha (x : Action Q P) (C : Prop) [Decidable C] : Decidable (x = .accept → C) :=
    match x with
    | .accept => decidable_of_iff C ⟨fun h _ => h, fun h => h rfl⟩
    | .shift _ | .reduce _ | .reject => isTrue fun h => by cases h
  unfold SafetyConditions
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)) <;>
    infer_instance

end Automaton

end Cslib.Language.LRParsing

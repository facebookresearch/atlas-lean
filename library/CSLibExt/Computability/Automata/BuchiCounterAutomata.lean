/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PDA.Basic
public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational.Words
public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.List

/-!
# Büchi counter automata and real-time Büchi one-counter automata

A $k$-counter machine has finitely many states, a finite input alphabet and $k$ counters holding
natural numbers. Each transition reads a letter or the empty word, tests every counter for zero,
moves to a new state and adds $0$, $1$ or $-1$ to every counter. A Büchi $k$-counter automaton
adds a set of accepting states; its ω-language is the set of infinite words with a run that visits
an accepting state infinitely often. A Büchi one-counter automaton is a pushdown automaton with
two stack symbols, so its ω-language is a context-free ω-language. For the real-time Büchi
one-counter automata over the seven-letter alphabet $\Omega$, this file fixes an enumeration
$(\mathcal{C}_z)_{z \in \mathbb{N}}$ and the sets of indices of five decision problems about their
ω-languages.

## Main definitions

* `Cslib.CounterAutomata.KCounterMachine`: a $k$-counter machine.
* `Cslib.CounterAutomata.KCounterMachine.Step`: one step between configurations.
* `Cslib.CounterAutomata.KCounterMachine.IsRealTime`: no transition reads the empty word.
* `Cslib.CounterAutomata.KCounterMachine.IsRun`: a run on an infinite word.
* `Cslib.CounterAutomata.KCounterMachine.IsDeterministic`: deterministic machines.
* `Cslib.CounterAutomata.BuchiCounterAutomaton`: a Büchi $k$-counter automaton.
* `Cslib.CounterAutomata.BuchiCounterAutomaton.IsAcceptingRun`: accepting runs.
* `Cslib.CounterAutomata.BuchiCounterAutomaton.language`: the ω-language.
* `Cslib.CounterAutomata.BuchiCounterAutomaton.IsUnambiguous`: at most one accepting run on each
  infinite word.
* `Cslib.Automata.PDA.buchiLanguage`: the Büchi ω-language of a pushdown automaton.
* `Cslib.CounterAutomata.Omega`: the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$.
* `Cslib.CounterAutomata.realTimeOneCounter`: the enumeration $(\mathcal{C}_z)_{z \in \mathbb{N}}$.
* `Cslib.CounterAutomata.universalityProblem`, `Cslib.CounterAutomata.regularityProblem`,
  `Cslib.CounterAutomata.complementabilityProblem`,
  `Cslib.CounterAutomata.determinizabilityProblem` and
  `Cslib.CounterAutomata.unambiguityProblem`: the five sets of indices.

## Main results

* `Cslib.CounterAutomata.BuchiCounterAutomaton.exists_pda_buchiLanguage_eq`: a Büchi one-counter
  automaton is a pushdown automaton with stack alphabet $\{Z_0, A\}$ and the same ω-language.

## Implementation notes

* The empty word $\lambda$ is `none`, the zero test of a counter is an element of `Fin 2` and the
  change of a counter is a `SignType`, whose values $0$, $1$ and $-1$ are the allowed changes.
* A configuration is main's `Cslib.CounterMachine.Configuration K k`, the pair of a state in `K`
  and the counter contents `Fin k → ℕ`.
* Infinite words, ω-languages and ω-regularity are CSLib's `Cslib.ωSequence`, `Cslib.ωLanguage`
  and `Cslib.ωLanguage.IsRegular`.
* Main's `Cslib.Decidability.OneCounterAutomaton` is a different model and is not reused: its
  updates are arbitrary integers, it cannot test a counter for being nonzero, and it reads finite
  words and accepts at an exact final configuration. Main's `Cslib.CounterMachine` (counter
  machines with terminal states) has no input alphabet and is not reused either.
* Main's `Cslib.Automata.OneWayCounterMachine` is not reused: it reads finite words followed by a
  right end-marker, and its moves that keep the input head in place still read the symbol under
  the head, while a λ-transition here reads nothing.
* Predicates, the enumeration and the sets of indices are `abbrev`s, so that files importing this
  one can unfold them.
* Pushdown automata are main's `Cslib.Automata.PDA`, and a step reading a label is its
  `Cslib.Automata.PDA.Step` from the remaining input given by the label to the empty input.
* Determinism, the enumeration and Büchi acceptance for pushdown automata are not defined in the
  source; `KCounterMachine.IsDeterministic`, `realTimeOneCounter` and
  `Cslib.Automata.PDA.buchiLanguage` are conventions introduced here.

## References

* [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definitions 3.4 and 3.5,
  the remark after them, the conventions before Theorem 3.9, and Theorems 3.9, 3.17, 3.19 and
  3.21)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is
  used (pp. 8–9, 11, 13, 15 and 16).
-/

public section

namespace Cslib.CounterAutomata

open Filter

/-- **$k$-counter machine.** For a natural number $k$, a $k$-counter machine
$M = (K, \Sigma, \Delta, q_0)$ consists of a finite set $K$ of states, a finite input alphabet
$\Sigma$ (the type `A`), an initial state $q_0 \in K$ and a transition relation
$\Delta \subseteq K \times (\Sigma \cup \{\lambda\}) \times \{0,1\}^k \times K \times \{0,1,-1\}^k$,
where $\lambda$ is the empty word. A transition $(q, b, i_1, \ldots, i_k, q', j_1, \ldots, j_k)$
goes from state $q$ to state $q'$ reading $b$; it requires each counter $m$ to be zero when
$i_m = 0$ and nonzero when $i_m = 1$, and it adds $j_m$ to counter $m$. A counter tested zero is
never decremented: $i_m = 0$ forces $j_m \ne -1$. Here $\lambda$ is `none`, a zero test is an
element of `Fin 2` and a counter change is a `SignType`. The source takes $k \ge 1$; the definition
makes sense for every $k$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definition
3.4)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 8). -/
structure KCounterMachine (K A : Type*) [Finite K] [Finite A] (k : ℕ) where
  /-- The initial state $q_0$. -/
  init : K
  /-- The transition relation $\Delta$: tuples of a source state, a letter (or `none` for the
  empty word), the zero tests, a target state and the counter changes. -/
  trans : Set (K × Option A × (Fin k → Fin 2) × K × (Fin k → SignType))
  /-- A counter tested zero is never decremented. -/
  change_ne_neg_one : ∀ q b i q' j, (q, b, i, q', j) ∈ trans → ∀ m, i m = 0 → j m ≠ -1

namespace KCounterMachine

variable {K A : Type*} [Finite K] [Finite A] {k : ℕ}

/-- **Step of a $k$-counter machine.** Let $M$ be a $k$-counter machine with finite set of states
$K$, finite input alphabet $\Sigma$ and transition relation $\Delta$, whose transitions
$(q, b, i_1, \ldots, i_k, q', j_1, \ldots, j_k)$ read a letter or the empty word $b$, test the
counters ($i_m \in \{0, 1\}$) and change them ($j_m \in \{0, 1, -1\}$). Configurations of $M$ are
pairs $(q, c)$ of a state $q \in K$ and counter contents $c = (c_1, \ldots, c_k) \in \mathbb{N}^k$.
Reading $b$ (a letter of $\Sigma$, or the empty word $\lambda$, written `none`), $M$ steps from
$(q, c)$ to $(q', c')$ when $\Delta$ contains a transition
$(q, b, i_1, \ldots, i_k, q', j_1, \ldots, j_k)$ such that, for every counter $m$, $i_m = 0$ exactly
when $c_m = 0$, and $c'_m = c_m + j_m$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definition
3.4)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 8). -/
abbrev Step (M : KCounterMachine K A k) (b : Option A)
    (x y : Cslib.CounterMachine.Configuration K k) : Prop :=
  ∃ i j, (x.1, b, i, y.1, j) ∈ M.trans ∧ (∀ m, x.2 m = 0 ↔ i m = 0) ∧
    ∀ m, (y.2 m : ℤ) = (x.2 m : ℤ) + (j m : ℤ)

/-- **Real-time $k$-counter machine.** A $k$-counter machine (finitely many states, a finite input
alphabet $\Sigma$, an initial state and a transition relation whose transitions read a letter of
$\Sigma$ or the empty word $\lambda$ while testing and changing $k$ counters) is real time when none
of its transitions reads $\lambda$ (written `none`): every transition reads a letter of $\Sigma$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definition
3.4)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 8). -/
abbrev IsRealTime (M : KCounterMachine K A k) : Prop :=
  ∀ q i q' j, (q, none, i, q', j) ∉ M.trans

/-- **Run of a $k$-counter machine on an infinite word.** Let $M$ be a $k$-counter machine with
finite set of states $K$, finite input alphabet $\Sigma$ and initial state $q_0$. A configuration is
a pair of a state and the contents $(c_1, \ldots, c_k) \in \mathbb{N}^k$ of the counters, and $M$
steps from one configuration to another reading a letter of $\Sigma$ or the empty word $\lambda$ as
its transitions allow. A run of $M$ on an infinite word $\sigma = a_0 a_1 a_2 \cdots$ over $\Sigma$
is a sequence $x_0, x_1, x_2, \ldots$ of configurations with $x_0 = (q_0, 0, \ldots, 0)$ for which
there are labels $b_0, b_1, b_2, \ldots$, each a letter of $\Sigma$ or $\lambda$ (written `none`),
such that $M$ steps from $x_n$ to $x_{n+1}$ reading $b_n$ for every $n$, and the concatenation
$b_0 b_1 b_2 \cdots$ of the labels, to which $\lambda$ contributes nothing, is $\sigma$: each finite
concatenation $b_0 \cdots b_{n-1}$ is a prefix of $\sigma$, and these prefixes are arbitrarily long
(main's `ωSequence.Spells`, for the finite words $b_n$).

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definition
3.4)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(pp. 8–9). -/
abbrev IsRun (M : KCounterMachine K A k) (σ : ωSequence A)
    (x : ℕ → Cslib.CounterMachine.Configuration K k) : Prop :=
  x 0 = (M.init, 0) ∧ ∃ b : ℕ → Option A, (∀ n, M.Step (b n) (x n) (x (n + 1))) ∧
    (ωSequence.mk fun n => (b n).toList).Spells σ

/-- **Deterministic $k$-counter machine.** Let $M$ be a $k$-counter machine whose transition
relation $\Delta$ consists of tuples $(q, b, i, q', j)$: a source state $q$, a letter or the empty
word $b$, a vector $i \in \{0, 1\}^k$ of zero tests, a target state $q'$ and a vector
$j \in \{0, 1, -1\}^k$ of counter changes. Then $M$ is deterministic when, for every $q$, $b$ and
$i$, $\Delta$ contains at most one transition $(q, b, i, q', j)$, and no $q$ and $i$ have both a
transition reading the empty word (written `none`) and a transition reading a letter. The source
uses deterministic real-time Büchi one-counter automata without defining them.

Source: introduced here, for the deterministic real-time Büchi one-counter automata of [O. Finkel,
*Highly Undecidable Problems For Infinite Computations* (§3, before Theorem 3.19)][finkel2009highly]
(not read; unverified); read in arXiv:0901.0373v1, whose numbering is used (p. 15). -/
abbrev IsDeterministic (M : KCounterMachine K A k) : Prop :=
  (∀ q b i q₁ j₁ q₂ j₂, (q, b, i, q₁, j₁) ∈ M.trans → (q, b, i, q₂, j₂) ∈ M.trans →
    q₁ = q₂ ∧ j₁ = j₂) ∧
  ∀ q i q₁ j₁ a q₂ j₂, (q, none, i, q₁, j₁) ∈ M.trans → (q, some a, i, q₂, j₂) ∉ M.trans

end KCounterMachine

/-- **Büchi $k$-counter automaton.** For a natural number $k$, a Büchi $k$-counter automaton
$M = (K, \Sigma, \Delta, q_0, F)$ consists of a $k$-counter machine $(K, \Sigma, \Delta, q_0)$ and a
set $F \subseteq K$ of accepting states. Here the $k$-counter machine has a finite set $K$ of
states, a finite input alphabet $\Sigma$ (the type `A`), an initial state $q_0$ and a transition
relation $\Delta$ whose transitions read a letter of $\Sigma$ or the empty word, test each of $k$
counters holding natural numbers for zero and add $0$, $1$ or $-1$ to it. The source takes
$k \ge 1$; the definition makes sense for every $k$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definition
3.5)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 9). -/
structure BuchiCounterAutomaton (K A : Type*) [Finite K] [Finite A] (k : ℕ)
    extends KCounterMachine K A k where
  /-- The set $F$ of accepting states. -/
  accept : Set K

namespace BuchiCounterAutomaton

variable {K A : Type*} [Finite K] [Finite A] {k : ℕ}

/-- **Accepting run of a Büchi $k$-counter automaton.** Let $M$ be a Büchi $k$-counter automaton
with input alphabet $\Sigma$ and set $F$ of accepting states, and let $\sigma$ be an infinite word
over $\Sigma$. Runs of $M$ on $\sigma$ are the sequences of configurations (pairs of a state and the
contents of the $k$ counters) that start in the initial state with every counter $0$ and follow
steps of $M$ whose labels, letters or the empty word, spell all of $\sigma$. Such a run is accepting
when some state of $F$ occurs infinitely often in it.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definitions 3.4 and
3.5)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(pp. 8–9). -/
abbrev IsAcceptingRun (M : BuchiCounterAutomaton K A k) (σ : ωSequence A)
    (x : ℕ → Cslib.CounterMachine.Configuration K k) : Prop :=
  M.IsRun σ x ∧ ∃ q ∈ M.accept, ∃ᶠ n in atTop, (x n).1 = q

/-- **ω-language of a Büchi $k$-counter automaton.** The ω-language $L(M)$ of a Büchi $k$-counter
automaton $M$ with input alphabet $\Sigma$ is the set of infinite words $\sigma$ over $\Sigma$ on
which $M$ has an accepting run: a run that starts in the initial state with every counter $0$, reads
all of $\sigma$, and in which some accepting state occurs infinitely often.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Definition
3.5)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 9). -/
abbrev language (M : BuchiCounterAutomaton K A k) : ωLanguage A :=
  ωLanguage.ofSet {σ | ∃ x, M.IsAcceptingRun σ x}

/-- **Non-ambiguous Büchi $k$-counter automaton.** A Büchi $k$-counter automaton $M$ is non
ambiguous when every infinite word $\sigma$ over its input alphabet has at most one accepting run:
at most one sequence of configurations of $M$ that starts in the initial state with every counter
$0$, follows steps of $M$ reading all of $\sigma$, and visits some accepting state infinitely often.
The source defines this for real-time Büchi one-counter automata.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, before Theorem
3.21)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 16). -/
abbrev IsUnambiguous (M : BuchiCounterAutomaton K A k) : Prop :=
  ∀ σ, {x | M.IsAcceptingRun σ x}.Subsingleton

end BuchiCounterAutomaton

/-- **Büchi ω-language of a pushdown automaton.** Let $P$ be a pushdown automaton with input
alphabet $T$, states $S$, stack alphabet $\Gamma$, start state $p_0$ and initial stack symbol $Z_0$:
each transition reads a letter of $T$ or the empty word $\lambda$ (written `none`) in some state,
pops the top stack symbol, pushes a word over $\Gamma$ and moves to a new state. Let
$F \subseteq S$. A run of $P$ on an infinite word $w = a_0 a_1 a_2 \cdots$ over $T$ is a sequence
$(p_0, s_0), (p_1, s_1), \ldots$ of states and stack words, listed from the top, with $s_0 = Z_0$,
for which there are labels $b_0, b_1, \ldots$, each a letter of $T$ or $\lambda$, such that for
every $n$ the automaton moves from state $p_n$ and stack $s_n$ to state $p_{n+1}$ and stack
$s_{n+1}$ by one transition reading $b_n$ (`PDA.Step`, from the configuration whose remaining input
is $b_n$ to the one with no remaining input), and the concatenation $b_0 b_1 b_2 \cdots$ of the
labels, to which $\lambda$ contributes nothing, is $w$: each finite concatenation
$b_0 \cdots b_{n-1}$ is a prefix of $w$, and these prefixes are arbitrarily long (main's
`ωSequence.Spells`, for the finite words $b_n$). The Büchi ω-language of $(P, F)$ is the set of
infinite words over $T$ with a run in which some state of $F$ occurs infinitely often. The source
refers to Büchi pushdown automata without defining them; this definition follows its conventions for
runs and Büchi acceptance of counter automata.

Source: introduced here, following the runs and Büchi acceptance of counter automata in [O. Finkel,
*Highly Undecidable Problems For Infinite Computations* (§3, Definitions 3.4 and 3.5 and the remark
after them)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is
used (pp. 8–9). -/
abbrev _root_.Cslib.Automata.PDA.buchiLanguage {T S Γ : Type*} (P : Cslib.Automata.PDA T S Γ)
    (F : Set S) : ωLanguage T :=
  ωLanguage.ofSet {w | ∃ x : ℕ → S × List Γ, x 0 = (P.start, [P.startStack]) ∧
    ∃ b : ℕ → Option T,
      (∀ n, P.Step ⟨(x n).1, (b n).toList, (x n).2⟩ ⟨(x (n + 1)).1, [], (x (n + 1)).2⟩) ∧
      (ωSequence.mk fun n => (b n).toList).Spells w ∧
      ∃ q ∈ F, ∃ᶠ n in atTop, (x n).1 = q}

namespace BuchiCounterAutomaton

variable {K A : Type*} [Finite K] [Finite A]

/-- The word over $\{Z_0, A\}$ (`false` is $Z_0$, `true` is $A$) that the pushdown automaton of a
Büchi one-counter automaton pushes after popping `γ`, for the counter change `d`. -/
private def pushWord : Bool → SignType → List Bool
  | false, .pos => [true, false]
  | false, _ => [false]
  | true, .zero => [true]
  | true, .pos => [true, true]
  | true, .neg => []

/-- The stack word $A^c Z_0$ (`false` is $Z_0$, `true` is $A$) standing for the counter value
`c`. -/
private abbrev stk (c : ℕ) : List Bool := List.replicate c true ++ [false]

/-- The pushdown automaton of a Büchi one-counter automaton $M$: its states and start state are
those of $M$, its stack alphabet is $\{Z_0, A\}$ (`false` is $Z_0$, `true` is $A$) with initial
stack symbol $Z_0$, and each transition of $M$ testing zero (nonzero) becomes a transition popping
$Z_0$ ($A$) and pushing `pushWord`. -/
private noncomputable def toPDA (M : BuchiCounterAutomaton K A 1) :
    Cslib.Automata.PDA A K Bool where
  step q b γ := (Set.toFinite ((fun t : K × Option A × (Fin 1 → Fin 2) × K × (Fin 1 → SignType) =>
      (t.2.2.2.1, pushWord γ (t.2.2.2.2 0))) ''
      {t | t ∈ M.trans ∧ t.1 = q ∧ t.2.1 = b ∧ t.2.2.1 0 = if γ then 1 else 0})).toFinset
  start := M.init
  startStack := false

/-- The transitions of `toPDA M` from state `q`, reading `b` and popping `γ`. -/
private theorem mem_toPDA_step (M : BuchiCounterAutomaton K A 1) {q q' : K} {b : Option A}
    {γ : Bool} {u : List Bool} :
    (q', u) ∈ (toPDA M).step q b γ ↔
      ∃ i j, (q, b, i, q', j) ∈ M.trans ∧ (i 0 = if γ then 1 else 0) ∧ u = pushWord γ (j 0) := by
  simp only [toPDA, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q₀, b₀, i, q₁, j⟩, ⟨hmem, rfl, rfl, hi⟩, rfl, rfl⟩
    exact ⟨i, j, hmem, hi, rfl⟩
  · rintro ⟨i, j, hmem, hi, rfl⟩
    exact ⟨⟨q, b, i, q', j⟩, ⟨hmem, rfl, rfl, hi⟩, rfl, rfl⟩

/-- A transition of a pushdown automaton gives a step reading its label. -/
private theorem pdaStep_of_mem {T S Γ : Type*} {P : Cslib.Automata.PDA T S Γ} {q q' : S}
    {b : Option T} {γ : Γ} {u s : List Γ} (h : (q', u) ∈ P.step q b γ) :
    P.Step ⟨q, b.toList, γ :: s⟩ ⟨q', [], u ++ s⟩ := by
  cases b with
  | none => exact .epsilon h
  | some a => exact .consume h

/-- A step of a pushdown automaton reading `b` comes from a transition reading `b`. -/
private theorem mem_of_pdaStep {T S Γ : Type*} {P : Cslib.Automata.PDA T S Γ} {q q' : S}
    {b : Option T} {s s' : List Γ} (h : P.Step ⟨q, b.toList, s⟩ ⟨q', [], s'⟩) :
    ∃ γ rest u, s = γ :: rest ∧ s' = u ++ rest ∧ (q', u) ∈ P.step q b γ := by
  cases b with
  | none =>
    cases h with
    | epsilon h => exact ⟨_, _, _, rfl, rfl, h⟩
  | some a =>
    cases h with
    | consume h => exact ⟨_, _, _, rfl, rfl, h⟩

/-- A step of `toPDA M` from the stack $A^c Z_0$ is a step of $M$ from the counter value `c`. -/
private theorem toPDA_step_iff (M : BuchiCounterAutomaton K A 1) {b : Option A} {q q' : K}
    {c : ℕ} {s' : List Bool} :
    (toPDA M).Step ⟨q, b.toList, stk c⟩ ⟨q', [], s'⟩ ↔
      ∃ c', s' = stk c' ∧ M.Step b (q, fun _ => c) (q', fun _ => c') := by
  constructor
  · intro h
    obtain ⟨γ, rest, u, hs, rfl, hu⟩ := mem_of_pdaStep h
    obtain ⟨i, j, hmem, hi, rfl⟩ := (mem_toPDA_step M).mp hu
    have hwf := M.change_ne_neg_one _ _ _ _ _ hmem 0
    have hi' : ∀ m : Fin 1, i m = i 0 := fun m => by rw [Subsingleton.elim m 0]
    have hj' : ∀ m : Fin 1, j m = j 0 := fun m => by rw [Subsingleton.elim m 0]
    cases c with
    | zero =>
      simp only [stk, List.replicate_zero, List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hi0 : i 0 = 0 := by simpa using hi
      have hj := hwf hi0
      rcases hd : j 0 with _ | _ | _
      · refine ⟨0, by simp [pushWord, stk], i, j, hmem, fun m => by simp [hi', hi0],
          fun m => by simp [hj', hd]⟩
      · exact absurd hd hj
      · refine ⟨1, by simp [pushWord, stk], i, j, hmem, fun m => by simp [hi', hi0],
          fun m => by simp [hj', hd]⟩
    | succ k =>
      simp only [stk, List.replicate_succ, List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hi1 : i 0 = 1 := by simpa using hi
      rcases hd : j 0 with _ | _ | _
      · refine ⟨k + 1, by simp [pushWord, stk, List.replicate_succ], i, j, hmem,
          fun m => by simp [hi', hi1], fun m => by simp [hj', hd]⟩
      · refine ⟨k, by simp [pushWord, stk], i, j, hmem, fun m => by simp [hi', hi1],
          fun m => by simp [hj', hd]⟩
      · refine ⟨k + 2, by simp [pushWord, stk, List.replicate_succ], i, j, hmem,
          fun m => by simp [hi', hi1], fun m => by simp [hj', hd]; ring⟩
  · rintro ⟨c', rfl, i, j, hmem, hz, hc⟩
    have hwf := M.change_ne_neg_one _ _ _ _ _ hmem 0
    have hc0 := hc 0
    cases c with
    | zero =>
      have hi0 : i 0 = 0 := (hz 0).mp rfl
      have hj := hwf hi0
      have hmem' : (q', pushWord false (j 0)) ∈ (toPDA M).step q b false :=
        (mem_toPDA_step M).mpr ⟨i, j, hmem, by simp [hi0], rfl⟩
      have key : pushWord false (j 0) ++ [] = stk c' := by
        rcases hd : j 0 with _ | _ | _
        · rw [hd] at hc0
          have : c' = 0 := by simpa using hc0
          simp [pushWord, this, stk]
        · exact absurd hd hj
        · rw [hd] at hc0
          have : c' = 1 := by simpa using hc0
          simp [pushWord, this, stk]
      rw [← key]
      exact pdaStep_of_mem hmem'
    | succ k =>
      have hi1 : i 0 = 1 := by
        have h1 : i 0 ≠ 0 := fun h => absurd ((hz 0).mpr h) (Nat.succ_ne_zero k)
        revert h1
        generalize i 0 = t
        decide +revert
      have hmem' : (q', pushWord true (j 0)) ∈ (toPDA M).step q b true :=
        (mem_toPDA_step M).mpr ⟨i, j, hmem, by simp [hi1], rfl⟩
      have key : pushWord true (j 0) ++ stk k = stk c' := by
        rcases hd : j 0 with _ | _ | _
        · rw [hd] at hc0
          have : c' = k + 1 := by simp at hc0; omega
          simp [pushWord, this, stk, List.replicate_succ]
        · rw [hd] at hc0
          have : c' = k := by simp at hc0; omega
          simp [pushWord, this, stk]
        · rw [hd] at hc0
          have : c' = k + 2 := by simp at hc0; omega
          simp [pushWord, this, stk, List.replicate_succ]
      rw [← key]
      exact pdaStep_of_mem hmem'



/-- **One-counter automata as pushdown automata.** Let $M$ be a Büchi one-counter automaton with
finite set of states $K$, finite input alphabet $\Sigma$ (the type `A`), initial state $q_0$ and set
$F$ of accepting states, whose transitions read a letter or the empty word, test the counter for
zero, and add $0$, $1$ or $-1$ to it. Then $M$ is a pushdown automaton with stack alphabet
$\{Z_0, A\}$ (`false` is $Z_0$ and `true` is $A$) in which $Z_0$ always marks the bottom (every
transition keeps exactly one $Z_0$ on the stack, at its bottom). Precisely, some pushdown automaton
$P$ with states $K$, start state $q_0$, stack alphabet $\{Z_0, A\}$ and initial stack symbol $Z_0$,
whose transitions popping $Z_0$ push a word that ends with $Z_0$ and has no other $Z_0$, and whose
transitions popping $A$ push only $A$'s, has Büchi ω-language (with accepting states $F$) equal to
$L(M)$. So $L(M)$ is a context-free ω-language: a Büchi pushdown automaton accepts it. The source
states this as a remark without proof; derived here.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, remark after
Definition 3.5)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose
numbering is used (p. 9). -/
theorem exists_pda_buchiLanguage_eq (M : BuchiCounterAutomaton K A 1) :
    ∃ P : Cslib.Automata.PDA A K Bool, P.start = M.init ∧ P.startStack = false ∧
      (∀ q b q' u, (q', u) ∈ P.step q b false → u.getLast? = some false ∧ false ∉ u.dropLast) ∧
      (∀ q b q' u, (q', u) ∈ P.step q b true → false ∉ u) ∧
      P.buchiLanguage M.accept = M.language := by
  refine ⟨toPDA M, rfl, rfl, ?_, ?_, ?_⟩
  · intro q b q' u h
    obtain ⟨i, j, -, -, rfl⟩ := (mem_toPDA_step M).mp h
    rcases j 0 with _ | _ | _ <;> simp [pushWord]
  · intro q b q' u h
    obtain ⟨i, j, -, -, rfl⟩ := (mem_toPDA_step M).mp h
    rcases j 0 with _ | _ | _ <;> simp [pushWord]
  · ext w
    constructor
    · rintro ⟨y, hy0, b, hstep, hspell, hacc⟩
      -- every stack of the run has the form `stk c`
      have hinv : ∀ n, ∃ c, (y n).2 = stk c := by
        intro n
        induction n with
        | zero => exact ⟨0, by simp [hy0, toPDA, stk]⟩
        | succ n ih =>
          obtain ⟨c, hc⟩ := ih
          have h := hstep n
          rw [hc] at h
          obtain ⟨c', hc', -⟩ := (toPDA_step_iff M).mp h
          exact ⟨c', hc'⟩
      choose cnt hcnt using hinv
      refine ⟨fun n => ((y n).1, fun _ => cnt n), ⟨?_, b, fun n => ?_, hspell⟩, hacc⟩
      · have h0 : stk (cnt 0) = stk 0 := by rw [← hcnt 0, hy0]; rfl
        have : cnt 0 = 0 := by simpa [stk] using congrArg List.length h0
        simp only [this]
        rw [show M.init = (y 0).1 by rw [hy0]; rfl]
        rfl
      · have h := hstep n
        rw [hcnt n, hcnt (n + 1)] at h
        obtain ⟨c', hc', hM⟩ := (toPDA_step_iff M).mp h
        have : cnt (n + 1) = c' := by simpa [stk] using congrArg List.length hc'
        change M.Step (b n) ((y n).1, fun _ => cnt n) ((y (n + 1)).1, fun _ => cnt (n + 1))
        rw [this]
        exact hM
    · rintro ⟨x, ⟨hx0, b, hstep, hspell⟩, hacc⟩
      refine ⟨fun n => ((x n).1, stk ((x n).2 0)), ?_, b, fun n => ?_, hspell, hacc⟩
      · simp [hx0, toPDA, stk]
      · have ex : ∀ m, x m = ((x m).1, fun _ => (x m).2 0) :=
          fun m => Prod.ext rfl (eq_const_of_unique _)
        have h := hstep n
        rw [ex n, ex (n + 1)] at h
        exact (toPDA_step_iff M).mpr ⟨_, rfl, h⟩

end BuchiCounterAutomaton

/-- **The alphabet $\Omega$.** The seven-letter alphabet $\Omega = \{a, b, E, A, B, F, 0\}$, with
the letters `a`, `b`, `E`, `A`, `B`, `F` and `zero` (the letter $0$). The source enumerates the
real-time Büchi one-counter automata over $\Omega$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, before Theorem
3.9)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 11). -/
inductive Omega : Type where
  | a
  | b
  | E
  | A
  | B
  | F
  | zero

/-- The alphabet $\Omega = \{a, b, E, A, B, F, 0\}$ is finite.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, before Theorem
3.9)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 11). -/
instance instFiniteOmega : Finite Omega :=
  Finite.of_surjective ![Omega.a, .b, .E, .A, .B, .F, .zero] <| by
    rintro (_ | _ | _ | _ | _ | _ | _)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

/-- **Enumeration of the real-time Büchi one-counter automata over $\Omega$.** For each
$z \in \mathbb{N}$, the automaton $\mathcal{C}_z$ is a real-time Büchi one-counter automaton over
the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$, read off $z$ as follows. A real-time Büchi
one-counter automaton has a finite set of states, an initial state, a set of accepting states and
transitions $(q, x, t, q', d)$, each reading a letter $x$ in state $q$, requiring the counter to be
zero ($t = 0$) or nonzero ($t = 1$), moving to state $q'$ and adding $d \in \{0, 1, -1\}$ to the
counter, never $-1$ when $t = 0$. Mathlib's decoding of natural numbers (`Encodable.decode`) reads
$z$, when possible, as a tuple $(n, q_0, T, G)$ of a natural number $n$, a state
$q_0 \in \{0, \ldots, n\}$, a list $T$ of entries $(q, \ell, t, q', e)$ with states
$q, q' \in \{0, \ldots, n\}$, $\ell \in \{0, \ldots, 6\}$, $t \in \{0, 1\}$ and $e \in \{0, 1, 2\}$,
and a list $G$ of states. Then $\mathcal{C}_z$ has the states $0, \ldots, n$, the initial state
$q_0$, the accepting states those listed in $G$, and the transition $(q, x, t, q', d)$ for each
entry of $T$ except those with $t = 0$ and $e = 2$, where $x$ is the letter of $\Omega$ in position
$\ell$ of the list $a, b, E, A, B, F, 0$ (counting from $0$) and $d$ is $0$, $1$ or $-1$ for
$e = 0$, $1$ or $2$. When $z$ is not such a code, $\mathcal{C}_z$ has the single state $0$, no
transitions and no accepting states. The source fixes an effective enumeration of these automata
without describing one.

Source: introduced here, for the effective enumeration fixed in [O. Finkel, *Highly Undecidable
Problems For Infinite Computations* (§3, before Theorem 3.9)][finkel2009highly] (not read;
unverified); read in arXiv:0901.0373v1, whose numbering is used (p. 11). -/
abbrev realTimeOneCounter (z : ℕ) : Σ n : ℕ, BuchiCounterAutomaton (Fin (n + 1)) Omega 1 :=
  match Encodable.decode (α := Σ n : ℕ, Fin (n + 1) ×
      List (Fin (n + 1) × Fin 7 × Fin 2 × Fin (n + 1) × Fin 3) × List (Fin (n + 1))) z with
  | some ⟨n, q₀, T, G⟩ =>
    ⟨n,
      { init := q₀
        trans := {τ | ∃ q ℓ t q' e, (q, ℓ, t, q', e) ∈ T ∧ ¬(t = 0 ∧ e = 2) ∧
          τ = (q, some (![Omega.a, .b, .E, .A, .B, .F, .zero] ℓ), fun _ => t, q',
            fun _ => ![(0 : SignType), 1, -1] e)}
        change_ne_neg_one := by
          rintro q b i q' j ⟨q, ℓ, t, q', e, -, hte, hτ⟩ m hm
          simp only [Prod.mk.injEq] at hτ
          obtain ⟨-, -, rfl, -, rfl⟩ := hτ
          have key : ∀ (t : Fin 2) (e : Fin 3), ¬(t = 0 ∧ e = 2) → t = 0 →
              ![(0 : SignType), 1, -1] e ≠ -1 := by
            decide
          exact key t e hte hm
        accept := {q | q ∈ G} }⟩
  | none => ⟨0, { init := 0, trans := ∅, change_ne_neg_one := by simp, accept := ∅ }⟩

/-- **Universality problem for real-time Büchi one-counter automata.** Let $\mathcal{C}_z$ be the
real-time Büchi one-counter automaton over the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$ with
index $z$ in the enumeration `realTimeOneCounter`, and let $L(\mathcal{C}_z)$ be its ω-language, the
set of infinite words over $\Omega$ on which $\mathcal{C}_z$ has a run that starts in its initial
state with counter $0$, reads the whole word and visits an accepting state infinitely often. The
universality problem is the set of indices $z \in \mathbb{N}$ with
$L(\mathcal{C}_z) = \Omega^\omega$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Theorem
3.9)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 11). -/
abbrev universalityProblem : Set ℕ :=
  {z | (realTimeOneCounter z).2.language = ⊤}

/-- **Regularity problem for real-time Büchi one-counter automata.** Let $\mathcal{C}_z$ be the
real-time Büchi one-counter automaton over the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$ with
index $z$ in the enumeration `realTimeOneCounter`, and let $L(\mathcal{C}_z)$ be its ω-language, the
set of infinite words over $\Omega$ on which $\mathcal{C}_z$ has a run that starts in its initial
state with counter $0$, reads the whole word and visits an accepting state infinitely often. The
regularity problem is the set of indices $z \in \mathbb{N}$ for which $L(\mathcal{C}_z)$ is
ω-regular: accepted by a nondeterministic Büchi automaton with finitely many states (CSLib's
`ωLanguage.IsRegular`).

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Theorem
3.17)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 13). -/
abbrev regularityProblem : Set ℕ :=
  {z | (realTimeOneCounter z).2.language.IsRegular}

/-- **Complementability problem for real-time Büchi one-counter automata.** Let $\mathcal{C}_z$ be
the real-time Büchi one-counter automaton over the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$ with
index $z$ in the enumeration `realTimeOneCounter`, and let $L(\mathcal{C}_z)$ be its ω-language, the
set of infinite words over $\Omega$ on which $\mathcal{C}_z$ has a run that starts in its initial
state with counter $0$, reads the whole word and visits an accepting state infinitely often. The
complementability problem is the set of indices $z \in \mathbb{N}$ for which some index $y$ has
$L(\mathcal{C}_y) = \Omega^\omega \setminus L(\mathcal{C}_z)$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Theorem
3.19)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 15). -/
abbrev complementabilityProblem : Set ℕ :=
  {z | ∃ y, (realTimeOneCounter y).2.language = (realTimeOneCounter z).2.languageᶜ}

/-- **Determinizability problem for real-time Büchi one-counter automata.** Let $\mathcal{C}_z$ be
the real-time Büchi one-counter automaton over the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$ with
index $z$ in the enumeration `realTimeOneCounter`, and let $L(\mathcal{C}_z)$ be its ω-language, the
set of infinite words over $\Omega$ on which $\mathcal{C}_z$ has a run that starts in its initial
state with counter $0$, reads the whole word and visits an accepting state infinitely often. The
determinizability problem is the set of indices $z \in \mathbb{N}$ for which some index $y$ has
$\mathcal{C}_y$ deterministic and $L(\mathcal{C}_z) = L(\mathcal{C}_y)$, where deterministic
(`KCounterMachine.IsDeterministic`, a convention introduced here) means that for every state, letter
and zero test there is at most one transition.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Theorem
3.19)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 15). -/
abbrev determinizabilityProblem : Set ℕ :=
  {z | ∃ y, (realTimeOneCounter y).2.IsDeterministic ∧
    (realTimeOneCounter z).2.language = (realTimeOneCounter y).2.language}

/-- **Unambiguity problem for real-time Büchi one-counter automata.** Let $\mathcal{C}_z$ be the
real-time Büchi one-counter automaton over the alphabet $\Omega = \{a, b, E, A, B, F, 0\}$ with
index $z$ in the enumeration `realTimeOneCounter`, and let $L(\mathcal{C}_z)$ be its ω-language, the
set of infinite words over $\Omega$ on which $\mathcal{C}_z$ has an accepting run, a run that starts
in its initial state with counter $0$, reads the whole word and visits an accepting state infinitely
often. The unambiguity problem is the set of indices $z \in \mathbb{N}$ for which some index $y$ has
$\mathcal{C}_y$ non ambiguous, with at most one accepting run on each infinite word, and
$L(\mathcal{C}_z) = L(\mathcal{C}_y)$.

Source: [O. Finkel, *Highly Undecidable Problems For Infinite Computations* (§3, Theorem
3.21)][finkel2009highly] (not read; unverified); read in arXiv:0901.0373v1, whose numbering is used
(p. 16). -/
abbrev unambiguityProblem : Set ℕ :=
  {z | ∃ y, (realTimeOneCounter y).2.IsUnambiguous ∧
    (realTimeOneCounter z).2.language = (realTimeOneCounter y).2.language}

end Cslib.CounterAutomata

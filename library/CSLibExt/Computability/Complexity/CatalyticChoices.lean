/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CatalyticLogspace

/-!
# Valid catalytic machines with nondeterministic or random choices

A catalytic machine with choices, on CSLib's deterministic multi-tape Turing machines
`Turing.MultiTapeTM` over the binary alphabet, whose tape cells hold a bit or the blank symbol: a
machine with tapes $0$, $1$ and $2$ besides its read-only input tape and its write-only output
tape, where tape $0$ is the catalytic tape, tape $1$ holds the choices, read one way and never
changed, and tape $2$ is the work tape. As on the ATLAS roadmap page, the machine has one work
tape, of length $s$, and a catalytic tape of length $c \le 2^s$. The work tape starts with $0^s$
on its cells $0, \dots, s - 1$, and after every step it holds a bitstring of length $s$ on these
cells and blanks on its other cells, with its head between cells $-1$ and $s$, as the catalytic
tape of `CSLibExt.Computability.Complexity.CatalyticLogspace` does for its length $c$. A sequence
of choices is an infinite bit sequence $\omega$; the machine follows $\omega$ for $T$ steps with
the first $T + 1$ choices of $\omega$ on its choice tape.

* `choicesStart` and `WorkTapeConfined`: the start configuration, with $0^s$ on the work tape,
  and a work tape of length $s$.
* `RunsWithChoices`: a halting run that restores the catalytic tape and keeps the work tape, the
  catalytic tape and the choice tape within their bounds.
* `ValidWithChoices`: the machine has finitely many states, the catalytic space is at most
  $2^{s(n)}$ for work space $s(n)$, and for every input, every initial catalytic content and every
  sequence of choices, the machine halts after finitely many steps with the catalytic tape
  restored.
* `NondeterministicallyComputes` and `CoNondeterministicallyComputes`: some sequence of choices
  accepts exactly on the inputs where the function is $1$, or rejects exactly where it is $0$.
* `BoundedErrorComputes`, `UnboundedErrorComputes` and `ZeroErrorComputes`: for uniformly
  random choices the output is right with probability $\ge 2/3$, or above $1/2$, or it is
  always right or $\bot$, with $\bot$ of probability at most $1/2$. The probability is the
  fraction of the choice strings of a length $T + 1$ at which every run has halted after $T$
  steps.

The definitions are not exposed; their unfolding lemmas describe them for other modules.

## References

* M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not read;
  unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2, Definitions 1
  and 2 and the paragraph between them (p. 3).
-/

public section

set_option autoImplicit false

namespace Cslib.Complexity.Catalytic

open _root_.Turing

/-- **Start configuration of a catalytic machine with choices.** For a state $q_0$, an input $x$,
bitstrings $\tau$ and $\rho$ and $s \in \mathbb{N}$, the start configuration of a catalytic
machine with choices, with tapes $0$, $1$ and $2$, is in state $q_0$, has its input head at the
start of the input and an empty output tape, has the heads of tapes $0$, $1$ and $2$ on cell $0$,
and has tape $0$ (the catalytic tape) holding $\tau$, tape $1$ (the choice tape) holding $\rho$ and
tape $2$ (the work tape) holding $0^s$ on their first cells, and blanks on their other cells.

Source: the ATLAS roadmap page *Valid catalytic machines with nondeterministic or random
choices*, whose work tape of length $s$ starts as $0^s$, after M. Koucký, I. Mertz, E. Pyne and
S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not read; unverified); read in
arXiv:2504.08444v1, whose numbering and pages are used: §2, Definition 1 (p. 3). -/
def choicesStart {State : Type*} (q₀ : State) (x τ ρ : List Bool) (s : ℕ) :
    Cfg 3 Bool State x :=
  wordsCfg x (some q₀) ![τ, ρ, List.replicate s false] []

/-- The start configuration with choices is CSLib's `Turing.wordsCfg` in the given state, with
$\tau$, $\rho$ and $0^s$ on tapes $0$, $1$ and $2$ and an empty output. -/
theorem choicesStart_eq {State : Type*} (q₀ : State) (x τ ρ : List Bool) (s : ℕ) :
    choicesStart q₀ x τ ρ s = wordsCfg x (some q₀) ![τ, ρ, List.replicate s false] [] := by
  rw [choicesStart]

/-- **Work tape of length $s$.** A configuration of a machine with tapes $0$, $1$ and $2$ keeps a
work tape of length $s$ on tape $2$ when tape $2$ holds some bitstring $w \in \{0,1\}^s$ on its
cells $0, \dots, s - 1$ and blanks on all its other cells, and the head of tape $2$ is on a cell
$z$ with $-1 \le z \le s$. These are the clauses of `CatalyticTapeConfined` for tape $2$ and
length $s$.

Source: the ATLAS roadmap page *Valid catalytic machines with nondeterministic or random
choices*, whose machine has one work tape, of length $s$, after M. Koucký, I. Mertz, E. Pyne and
S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not read; unverified); read in
arXiv:2504.08444v1, whose numbering and pages are used: §2, Definition 1 (p. 3). -/
def WorkTapeConfined {State : Type*} {x : List Bool} (s : ℕ) (cfg : Cfg 3 Bool State x) :
    Prop :=
  (∃ w : List Bool, w.length = s ∧ cfg.workTapes 2 = tapeOfList w) ∧
    -1 ≤ cfg.workTapePos 2 ∧ cfg.workTapePos 2 ≤ s

/-- A configuration keeps a work tape of length `s` exactly when tape `2` holds a bitstring of
length `s` and blanks elsewhere, with its head between cells `-1` and `s`. -/
theorem workTapeConfined_iff {State : Type*} {x : List Bool} (s : ℕ)
    (cfg : Cfg 3 Bool State x) :
    WorkTapeConfined s cfg ↔
      (∃ w : List Bool, w.length = s ∧ cfg.workTapes 2 = tapeOfList w) ∧
        -1 ≤ cfg.workTapePos 2 ∧ cfg.workTapePos 2 ≤ s :=
  Iff.rfl

/-- **Catalytic run with choices.** Let $M$ be a deterministic multi-tape Turing machine over the
binary alphabet with tapes $0$, $1$ and $2$, read as a catalytic machine with choices: tape $0$ is
the catalytic tape, tape $1$ holds the choices and tape $2$ is the work tape. Let $x$ be an input,
$\tau$ and $\rho$ bitstrings and $s, c, T \in \mathbb{N}$, and let $\gamma$ be the start
configuration `choicesStart` for $x$, catalytic content $\tau$, choices $\rho$ and work-tape
length $s$: in the start state, with the input head at the start of the input, the heads of tapes
$0$, $1$ and $2$ on cell $0$, $\tau$ on tape $0$, $\rho$ on tape $1$, $0^s$ on tape $2$ and an empty
output tape. The run of $M$ from $\gamma$ is a catalytic run with choices, work space $s$,
catalytic space $c$ and $T$ steps when:

* after $T$ steps the machine is halted and tape $0$ holds $\tau$ again;
* after every number of steps, tape $2$ holds a bitstring of length $s$ and blanks elsewhere, with
  its head between cells $-1$ and $s$;
* after every number of steps, tape $0$ holds a bitstring of length $c$ and blanks elsewhere, with
  its head between cells $-1$ and $c$;
* after every number of steps, tape $1$ holds $\rho$ and blanks elsewhere, and no step moves its
  head to the left: the choices are read one way and never changed.

The catalytic-tape and choice-tape clauses are those of `RunsZeroError` in
`CSLibExt.Computability.Complexity.CatalyticLogspace`, and the work-tape clause is its
catalytic-tape clause for tape $2$ and length $s$.

Source: M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not
read; unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2,
Definition 1 and the paragraph after it (p. 3). -/
structure RunsWithChoices {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ) (x τ ρ : List Bool) (T : ℕ) : Prop where
  /-- After $T$ steps the machine is halted. -/
  halted : (tm.runFrom (choicesStart tm.q₀ x τ ρ s) T).Halted
  /-- After $T$ steps the catalytic tape holds $\tau$ again. -/
  restores : (tm.runFrom (choicesStart tm.q₀ x τ ρ s) T).workTapes 0 = tapeOfList τ
  /-- After every number of steps the work tape holds a bitstring of length $s$, with its head
  between cells $-1$ and $s$. -/
  work_tape : ∀ j : ℕ, WorkTapeConfined s (tm.runFrom (choicesStart tm.q₀ x τ ρ s) j)
  /-- After every number of steps the catalytic tape holds a bitstring of length $c$, with its
  head between cells $-1$ and $c$. -/
  catalytic_tape : ∀ j : ℕ,
    CatalyticTapeConfined c (tm.runFrom (choicesStart tm.q₀ x τ ρ s) j)
  /-- The choice tape is never changed. -/
  choices_read_only : ∀ j : ℕ,
    (tm.runFrom (choicesStart tm.q₀ x τ ρ s) j).workTapes 1 = tapeOfList ρ
  /-- The head of the choice tape never moves left. -/
  choices_one_way : ∀ j : ℕ, (tm.runFrom (choicesStart tm.q₀ x τ ρ s) j).workTapePos 1 ≤
    (tm.runFrom (choicesStart tm.q₀ x τ ρ s) (j + 1)).workTapePos 1

/-- **Valid catalytic machines with nondeterministic or random choices.** A deterministic
multi-tape Turing machine $M$ over the binary alphabet with tapes $0$, $1$ and $2$, read as a
catalytic machine with choices (tape $0$ the catalytic tape, tape $1$ the choices, tape $2$ the
work tape), is valid with work space $s$, catalytic space $c$
($s, c : \mathbb{N} \to \mathbb{N}$) when it has finitely many states, $c(n) \le 2^{s(n)}$ for
every $n$, and, for every input $x$ of length $n$, every initial catalytic content
$\tau \in \{0,1\}^{c(n)}$ and every infinite sequence of choices $\omega \in \{0,1\}^{\mathbb{N}}$,
there is $T$ such that the run of $M$ on $x$ from $\tau$, with $0^{s(n)}$ on the work tape and the
first $T + 1$ choices of $\omega$ on the choice tape, is a catalytic run with choices, work space
$s(n)$, catalytic space $c(n)$ and $T$ steps: it halts after $T$ steps with $\tau$ restored, and
its work tape keeps length $s(n)$. Restoration is required on every sequence of choices, not
merely with high probability. The work tape of length $s(n)$ starting as $0^{s(n)}$ and the bound
$c(n) \le 2^{s(n)}$ are those of the ATLAS roadmap page *Valid catalytic machines with
nondeterministic or random choices*.

Source: M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not
read; unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2,
Definition 1 and the paragraph after it (p. 3). -/
def ValidWithChoices {State : Type*} (tm : MultiTapeTM 3 Bool State) (s c : ℕ → ℕ) : Prop :=
  Finite State ∧ (∀ n : ℕ, c n ≤ 2 ^ s n) ∧
    ∀ (x : List Bool) (τ : Fin (c x.length) → Bool) (ω : ℕ → Bool),
      ∃ T : ℕ, RunsWithChoices tm (s x.length) (c x.length) x (List.ofFn τ)
        (List.ofFn fun i : Fin (T + 1) ↦ ω i) T

/-- A machine is valid exactly when it has finitely many states, its catalytic space is at most
`2 ^ s n` for every `n`, and every input, initial catalytic content and sequence of choices give
a catalytic run with choices of some number `T` of steps, read with the first `T + 1` choices. -/
theorem validWithChoices_iff {State : Type*} (tm : MultiTapeTM 3 Bool State) (s c : ℕ → ℕ) :
    ValidWithChoices tm s c ↔
      Finite State ∧ (∀ n : ℕ, c n ≤ 2 ^ s n) ∧
        ∀ (x : List Bool) (τ : Fin (c x.length) → Bool) (ω : ℕ → Bool),
          ∃ T : ℕ, RunsWithChoices tm (s x.length) (c x.length) x (List.ofFn τ)
            (List.ofFn fun i : Fin (T + 1) ↦ ω i) T :=
  Iff.rfl

/-- **Nondeterministic catalytic computation.** A valid catalytic machine $M$ with choices, work
space $s$, catalytic space $c$ computes a Boolean function $f$ nondeterministically when, for
every input $x$ of length $n$ and every initial catalytic content $\tau \in \{0,1\}^{c(n)}$,
$f(x) = 1$ exactly when some sequence of choices $\omega$ leads to acceptance: for some $T$ the
machine, run on $x$ from $\tau$ with $0^{s(n)}$ on the work tape and the first $T + 1$ choices of
$\omega$, is halted after $T$ steps with output $[1]$. A run that halts with an output other than
$[1]$ or $[0]$ counts as not accepting.

Source: M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not
read; unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2,
Definition 2 (p. 3). -/
def NondeterministicallyComputes {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) : Prop :=
  ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
    (f x = true ↔ ∃ (ω : ℕ → Bool) (T : ℕ),
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
        (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).Halted ∧
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
        (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).output = [true])

/-- A machine computes `f` nondeterministically exactly when it is valid and, for every input and
initial catalytic content, `f` is `true` exactly when some sequence of choices leads to output
`[true]`. -/
theorem nondeterministicallyComputes_iff {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) :
    NondeterministicallyComputes tm s c f ↔
      ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
        (f x = true ↔ ∃ (ω : ℕ → Bool) (T : ℕ),
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
            (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).Halted ∧
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
            (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).output = [true]) :=
  Iff.rfl

/-- **Co-nondeterministic catalytic computation.** A valid catalytic machine $M$ with choices,
work space $s$, catalytic space $c$ computes a Boolean function $f$ co-nondeterministically
when, for every input $x$ of length $n$ and every initial catalytic content
$\tau \in \{0,1\}^{c(n)}$, $f(x) = 0$ exactly when some sequence of choices $\omega$ leads to
rejection: for some $T$ the machine, run on $x$ from $\tau$ with $0^{s(n)}$ on the work tape and
the first $T + 1$ choices of $\omega$, is halted after $T$ steps with output $[0]$. A run that
halts with an output other than $[1]$ or $[0]$ counts as not rejecting.

Source: M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not
read; unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2,
Definition 2 (p. 3). -/
def CoNondeterministicallyComputes {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) : Prop :=
  ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
    (f x = false ↔ ∃ (ω : ℕ → Bool) (T : ℕ),
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
        (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).Halted ∧
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
        (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).output = [false])

/-- A machine computes `f` co-nondeterministically exactly when it is valid and, for every input
and initial catalytic content, `f` is `false` exactly when some sequence of choices leads to
output `[false]`. -/
theorem coNondeterministicallyComputes_iff {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) :
    CoNondeterministicallyComputes tm s c f ↔
      ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
        (f x = false ↔ ∃ (ω : ℕ → Bool) (T : ℕ),
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
            (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).Halted ∧
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
            (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) T).output = [false]) :=
  Iff.rfl

/-- **Bounded-error catalytic computation.** A valid catalytic machine $M$ with choices, work
space $s$, catalytic space $c$ computes a Boolean function $f$ with bounded error when, for
every input $x$ of length $n$ and every initial catalytic content $\tau \in \{0,1\}^{c(n)}$, the
probability that its output is $[f(x)]$, for uniformly random choices, is at least $2/3$: there
is $T$ such that, for every choice string $\rho \in \{0,1\}^{T + 1}$, the machine run on $x$ from
$\tau$ with $0^{s(n)}$ on the work tape and choices $\rho$ is halted after $T$ steps, and the
output after $T$ steps is $[f(x)]$ for at least two thirds of these $2^{T + 1}$ strings.

Source: M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not
read; unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2,
Definition 2 (p. 3). -/
def BoundedErrorComputes {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) : Prop :=
  ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool), ∃ T : ℕ,
    (∀ ρ : Fin (T + 1) → Bool,
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).Halted) ∧
    2 * 2 ^ (T + 1) ≤ 3 * Set.ncard {ρ : Fin (T + 1) → Bool |
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).output =
        [f x]}

/-- A machine computes `f` with bounded error exactly when it is valid and, for every input and
initial catalytic content, at some length `T + 1` every run has halted after `T` steps and at
least two thirds of the choice strings give output `[f x]`. -/
theorem boundedErrorComputes_iff {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) :
    BoundedErrorComputes tm s c f ↔
      ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool), ∃ T : ℕ,
        (∀ ρ : Fin (T + 1) → Bool,
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
            (s x.length)) T).Halted) ∧
        2 * 2 ^ (T + 1) ≤ 3 * Set.ncard {ρ : Fin (T + 1) → Bool |
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
            (s x.length)) T).output = [f x]} :=
  Iff.rfl

/-- **Unbounded-error catalytic computation.** A valid catalytic machine $M$ with choices, work
space $s$, catalytic space $c$ computes a Boolean function $f$ with unbounded error when, for
every input $x$ of length $n$ and every initial catalytic content $\tau \in \{0,1\}^{c(n)}$, the
probability that its output is $[f(x)]$, for uniformly random choices, exceeds $1/2$: there is
$T$ such that, for every choice string $\rho \in \{0,1\}^{T + 1}$, the machine run on $x$ from
$\tau$ with $0^{s(n)}$ on the work tape and choices $\rho$ is halted after $T$ steps, and the
output after $T$ steps is $[f(x)]$ for more than half of these $2^{T + 1}$ strings.

Source: M. Koucký, I. Mertz, E. Pyne and S. Sami, *Collapsing Catalytic Classes*, FOCS 2025 (not
read; unverified); read in arXiv:2504.08444v1, whose numbering and pages are used: §2,
Definition 2 (p. 3). -/
def UnboundedErrorComputes {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) : Prop :=
  ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool), ∃ T : ℕ,
    (∀ ρ : Fin (T + 1) → Bool,
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).Halted) ∧
    2 ^ (T + 1) < 2 * Set.ncard {ρ : Fin (T + 1) → Bool |
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).output =
        [f x]}

/-- A machine computes `f` with unbounded error exactly when it is valid and, for every input and
initial catalytic content, at some length `T + 1` every run has halted after `T` steps and more
than half of the choice strings give output `[f x]`. -/
theorem unboundedErrorComputes_iff {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) :
    UnboundedErrorComputes tm s c f ↔
      ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool), ∃ T : ℕ,
        (∀ ρ : Fin (T + 1) → Bool,
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
            (s x.length)) T).Halted) ∧
        2 ^ (T + 1) < 2 * Set.ncard {ρ : Fin (T + 1) → Bool |
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
            (s x.length)) T).output = [f x]} :=
  Iff.rfl

/-- **Zero-error catalytic computation.** A valid catalytic machine $M$ with choices, work space
$s$, catalytic space $c$ computes a Boolean function $f$ with zero error when, for every input
$x$ of length $n$ and every initial catalytic content $\tau \in \{0,1\}^{c(n)}$, its output is
always $[f(x)]$ or $\bot$, the empty output, and for uniformly random choices $\bot$ has
probability at most $1/2$: there is $T$ such that, for every choice string
$\rho \in \{0,1\}^{T + 1}$, the machine run on $x$ from $\tau$ with $0^{s(n)}$ on the work tape and
choices $\rho$ is halted after $T$ steps with output $[f(x)]$ or nothing, and the output is empty
for at most half of these $2^{T + 1}$ strings.

Source: the ATLAS roadmap page *Valid catalytic machines with nondeterministic or random
choices*. -/
def ZeroErrorComputes {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) : Prop :=
  ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool), ∃ T : ℕ,
    (∀ ρ : Fin (T + 1) → Bool,
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).Halted ∧
      ((tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).output =
          [f x] ∨
        (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).output =
          [])) ∧
    2 * Set.ncard {ρ : Fin (T + 1) → Bool |
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ) (s x.length)) T).output =
        []} ≤ 2 ^ (T + 1)

/-- A machine computes `f` with zero error exactly when it is valid and, for every input and
initial catalytic content, at some length `T + 1` every run has halted after `T` steps with output
`[f x]` or nothing, and at most half of the choice strings give no output. -/
theorem zeroErrorComputes_iff {State : Type*} (tm : MultiTapeTM 3 Bool State)
    (s c : ℕ → ℕ) (f : List Bool → Bool) :
    ZeroErrorComputes tm s c f ↔
      ValidWithChoices tm s c ∧ ∀ (x : List Bool) (τ : Fin (c x.length) → Bool), ∃ T : ℕ,
        (∀ ρ : Fin (T + 1) → Bool,
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
            (s x.length)) T).Halted ∧
          ((tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
              (s x.length)) T).output = [f x] ∨
            (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
              (s x.length)) T).output = [])) ∧
        2 * Set.ncard {ρ : Fin (T + 1) → Bool |
          (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)
            (s x.length)) T).output = []} ≤ 2 ^ (T + 1) :=
  Iff.rfl

end Cslib.Complexity.Catalytic

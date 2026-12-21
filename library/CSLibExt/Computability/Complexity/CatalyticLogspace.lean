/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import MathlibExt.Computability.Complexity
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg

/-!
# Catalytic logspace and its polynomial-time and zero-error variants

Catalytic machines and the classes $\mathsf{CL}$, $\mathsf{CLP}$, $\mathsf{CZPL}$ and
$\mathsf{CZPLP}$, on CSLib's deterministic multi-tape Turing machines `Turing.MultiTapeTM` over
the binary alphabet, whose tape cells hold a bit or the blank symbol.

* A catalytic machine has tapes $0, 1, \dots, k$ besides its read-only input tape and write-only
  output tape. Tape $0$ is the catalytic tape: for catalytic space $c$ it starts with an arbitrary
  bitstring $\tau \in \{0,1\}^c$ on its cells $0, \dots, c - 1$ and blanks on its other cells;
  after every step it holds some bitstring of length $c$ on these cells and blanks on the others,
  with its head between cells $-1$ and $c$; and it holds $\tau$ again when the machine halts
  (`CatalyticTapeConfined`, `RunsCatalytically`). Tapes $1, \dots, k$ are the work tapes: they
  start blank, and the work space of a run is the number of cells their heads visit, counted per
  tape as `Turing.MultiTapeNTM.RunPath.spaceUsedByTape` counts them and summed over the work
  tapes. The start configuration is CSLib's `Turing.wordsCfg` with $\tau$ on tape $0$.
* `CSPACE s c` is the class of decision problems decided in this way with work space $s(n)$ and
  catalytic space $c(n)$ on inputs of length $n$, and `CL` is the union over $d$ of the classes
  with work space $d \lfloor \log_2 (n + 1) \rfloor + d$, which stands for $d \log n$ as in
  `Cslib.Complexity.Classes.LogSpace`, and catalytic space $n^d$. `FCLP` (functions) and `CLP`
  (decision problems) add a polynomial step bound valid for every input and every initial
  catalytic content.
* A randomized catalytic machine has tapes $0, 1, \dots, k + 1$: the catalytic tape $0$, the
  random tape $1$ and the work tapes $2, \dots, k + 1$. With step bound $t$, the random tape
  starts with a random string of $t(n)$ bits; the machine never changes the random tape and never
  moves its head left, so it never returns to a random bit once its head has moved past it. A
  zero-error machine outputs the answer or nothing, the empty output standing for $\bot$
  (`RunsZeroError`, `ZeroErrorDecides`). `CZPL` allows any step bound and `CZPLP` a polynomial
  one.
* `clp_subset_cl` and `czplp_subset_czpl`: $\mathsf{CLP} \subseteq \mathsf{CL}$ and
  $\mathsf{CZPLP} \subseteq \mathsf{CZPL}$, from the definitions.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read): §1.2, §1.3 and footnote 2 (p. 555), Corollary 1.8 (p. 556), and §2.2 with
  Definitions 2.1, 2.3 and 2.4 (pp. 558–559).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read): §1.1 (p. 2), and §2.2 with Definitions 2.4 and 2.5 (p. 8).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Catalytic

open _root_.Turing MetaMathlibExt.ComplexityTheory

/-! ### Deterministic catalytic machines -/

/-- **Start configuration of a catalytic machine.** For a state $q_0$, an input $x$ and a
bitstring $\tau$, the catalytic start configuration of a machine with tapes $0, 1, \dots, k$ is in
state $q_0$, has its input head at the start of the input and an empty output tape, has the head
of every tape $0, 1, \dots, k$ on cell $0$, has tape $0$ (the catalytic tape) holding $\tau$ on its
cells $0, \dots, |\tau| - 1$ and blanks on its other cells, and has tapes $1, \dots, k$ (the work
tapes) blank.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.1 (p. 558).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.4 (p. 8).
-/
abbrev catalyticStart {k : ℕ} {State : Type*} (q₀ : State) (x τ : List Bool) :
    Cfg (k + 1) Bool State x :=
  wordsCfg x (some q₀) (Fin.cons τ fun _ ↦ []) []

/-- **Catalytic tape of length $c$.** A configuration of a machine with tapes $0, 1, \dots, k$
keeps a catalytic tape of length $c$ on tape $0$ when tape $0$ holds some bitstring
$w \in \{0,1\}^c$ on its cells $0, \dots, c - 1$ and blanks on all its other cells, and the head
of tape $0$ is on a cell $z$ with $-1 \le z \le c$.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.1 (p. 558).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.4 (p. 8).
-/
def CatalyticTapeConfined {k : ℕ} {State : Type*} {x : List Bool} (c : ℕ)
    (cfg : Cfg (k + 1) Bool State x) : Prop :=
  (∃ w : List Bool, w.length = c ∧ cfg.workTapes 0 = tapeOfList w) ∧
    -1 ≤ cfg.workTapePos 0 ∧ cfg.workTapePos 0 ≤ c

/-- **Halting catalytic run.** Let $M$ be a deterministic multi-tape Turing machine over the
binary alphabet with tapes $0, 1, \dots, k$, let $x$ be an input, $\tau$ and $o$ bitstrings and
$s, c, T \in \mathbb{N}$, and let $\gamma$ be the catalytic start configuration of $M$ for $x$ and
$\tau$: in the start state, with the input head at the start of the input, the heads of tapes
$0, 1, \dots, k$ on cell $0$, $\tau$ on tape $0$, blank work tapes and an empty output tape. Then
$M$ runs catalytically on $x$ from $\tau$ with work space $s$ and catalytic space $c$, and is halted
with output $o$ after $T$ steps, when:

* after $T$ steps from $\gamma$ the machine is halted, its output tape holds $o$, and tape $0$
  holds $\tau$ on its cells $0, \dots, |\tau| - 1$ and blanks on its other cells;
* every run path of $M$ from $\gamma$ (every prefix of its run) visits at most $s$ cells of the
  work tapes $1, \dots, k$, counting the cells visited on each work tape and summing over the work
  tapes;
* after every number of steps from $\gamma$, tape $0$ holds some bitstring of length $c$ on its
  cells $0, \dots, c - 1$ and blanks on its other cells, and its head is on a cell $z$ with
  $-1 \le z \le c$.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.1 (p. 558).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.4 (p. 8).
-/
structure RunsCatalytically {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (s c : ℕ) (x τ : List Bool) (T : ℕ) (o : List Bool) : Prop where
  /-- After $T$ steps the machine is halted. -/
  halted : (tm.runFrom (catalyticStart tm.q₀ x τ) T).Halted
  /-- After $T$ steps the output tape holds $o$. -/
  output_eq : (tm.runFrom (catalyticStart tm.q₀ x τ) T).output = o
  /-- After $T$ steps the catalytic tape holds $\tau$ again. -/
  restores : (tm.runFrom (catalyticStart tm.q₀ x τ) T).workTapes 0 = tapeOfList τ
  /-- Every run path from the start visits at most $s$ cells of the work tapes $1, \dots, k$. -/
  work_space : ∀ p : tm.RunPath x, p.head = catalyticStart tm.q₀ x τ →
    ∑ i : Fin k, p.spaceUsedByTape i.succ ≤ s
  /-- After every number of steps the catalytic tape holds a bitstring of length $c$, with its
  head between cells $-1$ and $c$. -/
  catalytic_tape : ∀ j : ℕ, CatalyticTapeConfined c (tm.runFrom (catalyticStart tm.q₀ x τ) j)

/-- **Catalytic computation of a function.** A deterministic multi-tape Turing machine $M$ over
the binary alphabet with tapes $0, 1, \dots, k$ computes a map $f$ from bitstrings to bitstrings
catalytically with work space $s : \mathbb{N} \to \mathbb{N}$ and catalytic space
$c : \mathbb{N} \to \mathbb{N}$ when, for every input $x$ of length $n$ and every initial catalytic
content $\tau \in \{0,1\}^{c(n)}$, there is $T \in \mathbb{N}$ such that $M$ runs catalytically on
$x$ from $\tau$ with work space $s(n)$ and catalytic space $c(n)$, and is halted with output $f(x)$
after $T$ steps.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.1 (p. 558).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.4 (p. 8).
-/
def CatalyticallyComputes {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (s c : ℕ → ℕ) (f : List Bool → List Bool) : Prop :=
  ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
    ∃ T : ℕ, RunsCatalytically tm (s x.length) (c x.length) x (List.ofFn τ) T (f x)

/-- **Step bound of a catalytic machine.** A deterministic multi-tape Turing machine $M$ over the
binary alphabet with tapes $0, 1, \dots, k$ halts within $t : \mathbb{N} \to \mathbb{N}$ steps for
catalytic space $c : \mathbb{N} \to \mathbb{N}$ when, for every input $x$ of length $n$ and every
initial catalytic content $\tau \in \{0,1\}^{c(n)}$, $M$ is halted after $t(n)$ steps from its
catalytic start configuration for $x$ and $\tau$.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.4 (p. 559).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.5 (p. 8).
-/
def CatalyticTimeBoundedBy {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (c t : ℕ → ℕ) : Prop :=
  ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
    (tm.runFrom (catalyticStart tm.q₀ x (List.ofFn τ)) (t x.length)).Halted

/-- **Catalytic space classes.** For $s, c : \mathbb{N} \to \mathbb{N}$, the class
$\mathsf{CSPACE}[s, c]$ consists of the decision problems $L$ for which there are
$k \in \mathbb{N}$, a finite type of states and a deterministic multi-tape Turing machine over the
binary alphabet with tapes $0, 1, \dots, k$ that computes the one-bit answer map
$x \mapsto [L(x)]$ catalytically with work space $s$ and catalytic space $c$.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.4 and the remark after it (p. 559).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definitions 2.4 and 2.5 (p. 8).
-/
def CSPACE (s c : ℕ → ℕ) : DecisionComplexityClass :=
  {L | ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 1) Bool State),
    CatalyticallyComputes tm s c fun x ↦ [L x]}

/-- **Catalytic logspace.** $\mathsf{CL} = \bigcup_{d \in \mathbb{N}} \mathsf{CSPACE}[s_d, c_d]$
with work space $s_d(n) = d \lfloor \log_2 (n + 1) \rfloor + d$ and catalytic space
$c_d(n) = n^d$: the decision problems $L$ for which, for some $d \in \mathbb{N}$, a catalytic
machine with a read-only input computes $x \mapsto [L(x)]$ catalytically, visiting at most
$d \lfloor \log_2 (n + 1) \rfloor + d$ work-tape cells on inputs of length $n$ and keeping a
catalytic tape of length $n^d$, whose arbitrary initial content it restores when it halts. The
bound $d \lfloor \log_2 (n + 1) \rfloor + d$ stands for $d \log n$, as in the class $\mathsf{L}$ of
deterministic logarithmic space.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.4 (p. 559).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.5 (p. 8).
-/
def CL : DecisionComplexityClass :=
  ⋃ d : ℕ, CSPACE (fun n ↦ d * Nat.log 2 (n + 1) + d) fun n ↦ n ^ d

/-- **Functions in polynomial-time catalytic logspace.** $\mathsf{FCLP}$, the class $\mathsf{CLP}$
taken as a class of functions, is the set of maps $f$ from bitstrings to bitstrings for which there
are $d \in \mathbb{N}$, a polynomial $p$ with natural-number coefficients, $k \in \mathbb{N}$, a
finite type of states and a deterministic multi-tape Turing machine $M$ over the binary alphabet
with tapes $0, 1, \dots, k$ such that $M$ computes $f$ catalytically with work space
$d \lfloor \log_2 (n + 1) \rfloor + d$ and catalytic space $n^d$ (a $\mathsf{CL}$ machine), and,
for every input $x$ of length $n$ and every initial catalytic content $\tau \in \{0,1\}^{n^d}$, $M$
is halted after $p(n)$ steps.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.4 (p. 559).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.5 (p. 8).
-/
def FCLP : Set (List Bool → List Bool) :=
  {f | ∃ (d : ℕ) (p : Polynomial ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (tm : MultiTapeTM (k + 1) Bool State),
    CatalyticallyComputes tm (fun n ↦ d * Nat.log 2 (n + 1) + d) (fun n ↦ n ^ d) f ∧
      CatalyticTimeBoundedBy tm (fun n ↦ n ^ d) fun n ↦ p.eval n}

/-- **Polynomial-time catalytic logspace.** $\mathsf{CLP}$ is the class of decision problems $L$
whose one-bit answer map $x \mapsto [L(x)]$ lies in $\mathsf{FCLP}$: for some $d \in \mathbb{N}$
and some polynomial $p$ with natural-number coefficients, a $\mathsf{CL}$ machine with work space
$d \lfloor \log_2 (n + 1) \rfloor + d$ and catalytic space $n^d$ computes $x \mapsto [L(x)]$
catalytically and is halted after $p(n)$ steps on every input $x$ of length $n$ from every
initial catalytic content $\tau \in \{0,1\}^{n^d}$.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), Definition 2.4 (p. 559).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), Definition 2.5 (p. 8).
-/
def CLP : DecisionComplexityClass :=
  {L | (fun x ↦ [L x]) ∈ FCLP}

/-- **CLP is contained in CL.** Every decision problem in $\mathsf{CLP}$ lies in $\mathsf{CL}$:
$\mathsf{CLP} \subseteq \mathsf{CL}$.

Sources:
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing
  Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the version
  read), §1.2, before Theorem 1.2 (p. 555).
- Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1
  (2025, the version read), §1.1 (p. 2).
-/
theorem clp_subset_cl : CLP ⊆ CL := by
  rintro L ⟨d, -, k, State, hState, tm, h, -⟩
  exact Set.mem_iUnion.mpr ⟨d, k, State, hState, tm, h⟩

/-! ### Zero-error randomized catalytic machines -/

/-- **Start configuration of a randomized catalytic machine.** For a state $q_0$, an input $x$
and bitstrings $\tau$ and $\rho$, the start configuration of a randomized catalytic machine with
tapes $0, 1, \dots, k + 1$ is in state $q_0$, has its input head at the start of the input and an
empty output tape, has the head of every tape $0, 1, \dots, k + 1$ on cell $0$, has tape $0$ (the
catalytic tape) holding $\tau$ on its cells $0, \dots, |\tau| - 1$ and tape $1$ (the random tape)
holding $\rho$ on its cells $0, \dots, |\rho| - 1$, both blank on their other cells, and has tapes
$2, \dots, k + 1$ (the work tapes) blank.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), Definition 2.3 (p. 559).
-/
abbrev randomizedStart {k : ℕ} {State : Type*} (q₀ : State) (x τ ρ : List Bool) :
    Cfg (k + 2) Bool State x :=
  wordsCfg x (some q₀) (Fin.cons τ (Fin.cons ρ fun _ ↦ [])) []

/-- **Zero-error randomized catalytic run.** Let $M$ be a deterministic multi-tape Turing machine
over the binary alphabet with tapes $0, 1, \dots, k + 1$, let $x$ be an input, $\tau$ and $\rho$
bitstrings, $s, c, T \in \mathbb{N}$ and $b$ a bit, and let $\gamma$ be the start configuration of
$M$ for $x$, catalytic content $\tau$ and random bits $\rho$: in the start state, with the input
head at the start of the input, the heads of tapes $0, 1, \dots, k + 1$ on cell $0$, $\tau$ on
tape $0$, $\rho$ on tape $1$, blank work tapes and an empty output tape. The run of $M$ from
$\gamma$ is a zero-error run with answer $b$, work space $s$, catalytic space $c$ and $T$ steps
when:

* after $T$ steps the machine is halted, its output tape holds either $[b]$ or nothing (the empty
  output stands for $\bot$), and tape $0$ holds $\tau$ on its cells $0, \dots, |\tau| - 1$ and
  blanks on its other cells;
* every run path of $M$ from $\gamma$ (every prefix of its run) visits at most $s$ cells of the
  work tapes $2, \dots, k + 1$, counting the cells visited on each work tape and summing over the
  work tapes;
* after every number of steps, tape $0$ holds some bitstring of length $c$ on its cells
  $0, \dots, c - 1$ and blanks on its other cells, and its head is on a cell $z$ with
  $-1 \le z \le c$;
* after every number of steps, tape $1$ holds $\rho$ on its cells $0, \dots, |\rho| - 1$ and
  blanks on its other cells (the random tape is never changed), and no step moves the head of
  tape $1$ to the left (a random bit is never read again once the head has moved past it).

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), §2.2: the definition of zero-sided error before Definition 2.3, and
Definition 2.3 (p. 559).
-/
structure RunsZeroError {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 2) Bool State)
    (s c : ℕ) (x τ ρ : List Bool) (T : ℕ) (b : Bool) : Prop where
  /-- After $T$ steps the machine is halted. -/
  halted : (tm.runFrom (randomizedStart tm.q₀ x τ ρ) T).Halted
  /-- After $T$ steps the output tape holds $[b]$ or nothing. -/
  answers : (tm.runFrom (randomizedStart tm.q₀ x τ ρ) T).output = [b] ∨
    (tm.runFrom (randomizedStart tm.q₀ x τ ρ) T).output = []
  /-- After $T$ steps the catalytic tape holds $\tau$ again. -/
  restores : (tm.runFrom (randomizedStart tm.q₀ x τ ρ) T).workTapes 0 = tapeOfList τ
  /-- Every run path from the start visits at most $s$ cells of the work tapes
  $2, \dots, k + 1$. -/
  work_space : ∀ p : tm.RunPath x, p.head = randomizedStart tm.q₀ x τ ρ →
    ∑ i : Fin k, p.spaceUsedByTape i.succ.succ ≤ s
  /-- After every number of steps the catalytic tape holds a bitstring of length $c$, with its
  head between cells $-1$ and $c$. -/
  catalytic_tape : ∀ j : ℕ,
    CatalyticTapeConfined c (tm.runFrom (randomizedStart tm.q₀ x τ ρ) j)
  /-- The random tape is never changed. -/
  random_read_only : ∀ j : ℕ,
    (tm.runFrom (randomizedStart tm.q₀ x τ ρ) j).workTapes 1 = tapeOfList ρ
  /-- The head of the random tape never moves left. -/
  random_one_way : ∀ j : ℕ, (tm.runFrom (randomizedStart tm.q₀ x τ ρ) j).workTapePos 1 ≤
    (tm.runFrom (randomizedStart tm.q₀ x τ ρ) (j + 1)).workTapePos 1

/-- **Zero-error randomized catalytic decision.** A deterministic multi-tape Turing machine $M$
over the binary alphabet with tapes $0, 1, \dots, k + 1$, read as a randomized catalytic machine
with random tape $1$, decides the decision problem $L$ with zero error in work space $s$,
catalytic space $c$ and step bound $t$ ($s, c, t : \mathbb{N} \to \mathbb{N}$) when, for every
input $x$ of length $n$ and every initial catalytic content $\tau \in \{0,1\}^{c(n)}$:

* for every random string $\rho \in \{0,1\}^{t(n)}$, the run of $M$ on $x$ from $\tau$ and $\rho$
  is a zero-error run with answer $L(x)$, work space $s(n)$, catalytic space $c(n)$ and $t(n)$
  steps: after $t(n)$ steps it is halted with output $[L(x)]$ or $\bot$ (the empty output), never a
  wrong answer, and with $\tau$ restored; every run path visits at most $s(n)$ work-tape cells;
  after every step tape $0$ holds a bitstring of length $c(n)$ and blanks elsewhere, with its head
  between cells $-1$ and $c(n)$; and the random tape is never changed and its head never moves left;
* the output after $t(n)$ steps is $\bot$ for at most half of the $2^{t(n)}$ random strings
  $\rho \in \{0,1\}^{t(n)}$:
  $2 \cdot \#\{\rho \in \{0,1\}^{t(n)} : \text{the output is } \bot\} \le 2^{t(n)}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), §2.2: the definition of zero-sided error before Definition 2.3, and
Definition 2.3 (p. 559). The source bounds the probability of $\bot$ by $1/3$ (footnote 2, p. 555,
and §2.2, p. 559).
-/
def ZeroErrorDecides {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 2) Bool State)
    (s c t : ℕ → ℕ) (L : DecisionProblem) : Prop :=
  ∀ (x : List Bool) (τ : Fin (c x.length) → Bool),
    (∀ ρ : Fin (t x.length) → Bool, RunsZeroError tm (s x.length) (c x.length) x
      (List.ofFn τ) (List.ofFn ρ) (t x.length) (L x)) ∧
    2 * Set.ncard {ρ : Fin (t x.length) → Bool |
      (tm.runFrom (randomizedStart tm.q₀ x (List.ofFn τ) (List.ofFn ρ)) (t x.length)).output =
        []} ≤ 2 ^ t x.length

/-- **Zero-error randomized catalytic logspace.** $\mathsf{CZPL}$ is the class of decision
problems $L$ for which there are $d \in \mathbb{N}$, a step bound $t : \mathbb{N} \to \mathbb{N}$,
$k \in \mathbb{N}$, a finite type of states and a deterministic multi-tape Turing machine over the
binary alphabet with tapes $0, 1, \dots, k + 1$ that, read as a randomized catalytic machine with
random tape $1$, decides $L$ with zero error in work space $d \lfloor \log_2 (n + 1) \rfloor + d$,
catalytic space $n^d$ and step bound $t$: for every input $x$ of length $n$, every initial catalytic
content $\tau \in \{0,1\}^{n^d}$ and every random string $\rho \in \{0,1\}^{t(n)}$, it is halted
after $t(n)$ steps with output $[L(x)]$ or $\bot$, never a wrong answer, and with $\tau$ restored,
every run path visits at most $d \lfloor \log_2 (n + 1) \rfloor + d$ work-tape cells, after every
step the catalytic tape holds a bitstring of length $n^d$ with its head between cells $-1$ and
$n^d$, and the random tape is never changed and its head never moves left; and for every $x$ and
$\tau$ the output is $\bot$ for at most half of the random strings.

The step bound $t$ is arbitrary, and it also fixes the number $t(n)$ of random bits.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), Definitions 2.3 and 2.4 (p. 559), for zero-error randomized
catalytic machines and their space classes, and Corollary 1.8 (p. 556), which names the class. The
source bounds the probability of $\bot$ by $1/3$ (footnote 2, p. 555, and §2.2, p. 559).
-/
def CZPL : DecisionComplexityClass :=
  {L | ∃ (d : ℕ) (t : ℕ → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (tm : MultiTapeTM (k + 2) Bool State),
    ZeroErrorDecides tm (fun n ↦ d * Nat.log 2 (n + 1) + d) (fun n ↦ n ^ d) t L}

/-- **Zero-error polynomial-time catalytic logspace.** $\mathsf{CZPLP}$ is the class of decision
problems decided as in $\mathsf{CZPL}$ by machines with a polynomial step bound: the decision
problems $L$ for which there are $d \in \mathbb{N}$, a polynomial $p$ with natural-number
coefficients, $k \in \mathbb{N}$, a finite type of states and a deterministic multi-tape Turing
machine over the binary alphabet with tapes $0, 1, \dots, k + 1$ that, read as a randomized
catalytic machine with random tape $1$, decides $L$ with zero error in work space
$d \lfloor \log_2 (n + 1) \rfloor + d$, catalytic space $n^d$ and step bound $p$: on every input $x$
of length $n$, from every initial catalytic content $\tau \in \{0,1\}^{n^d}$ and with every random
string $\rho \in \{0,1\}^{p(n)}$, it is halted after $p(n)$ steps with output $[L(x)]$ or $\bot$
(the empty output), never a wrong answer, and with $\tau$ restored, every run path visits at most
$d \lfloor \log_2 (n + 1) \rfloor + d$ work-tape cells, after every step the catalytic tape holds a
bitstring of length $n^d$ with its head between cells $-1$ and $n^d$, and the random tape is never
changed and its head never moves left; and for every $x$ and $\tau$ the output is $\bot$ for at most
half of the random strings.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), Definitions 2.3 and 2.4 (p. 559). The source bounds the
probability of $\bot$ by $1/3$ (footnote 2, p. 555, and §2.2, p. 559).
-/
def CZPLP : DecisionComplexityClass :=
  {L | ∃ (d : ℕ) (p : Polynomial ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (tm : MultiTapeTM (k + 2) Bool State),
    ZeroErrorDecides tm (fun n ↦ d * Nat.log 2 (n + 1) + d) (fun n ↦ n ^ d) (fun n ↦ p.eval n)
      L}

/-- **CZPLP is contained in CZPL.** Every decision problem in $\mathsf{CZPLP}$ lies in
$\mathsf{CZPL}$: $\mathsf{CZPLP} \subseteq \mathsf{CZPL}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), Corollary 1.8 (p. 556). The source states
$\mathsf{CZPL} = \mathsf{CZPLP}$; the inclusion is derived here from the definitions.
-/
theorem czplp_subset_czpl : CZPLP ⊆ CZPL := by
  rintro L ⟨d, p, k, State, hState, tm, h⟩
  exact ⟨d, fun n ↦ p.eval n, k, State, hState, tm, h⟩

end Cslib.Complexity.Catalytic

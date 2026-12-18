/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Primrec.List

/-!
# Timeline-based planning over dense time

Timeline-based planning in the setting of Bozzelli, Molinari, Montanari and Peron. A state variable
takes values in a finite domain, and its behaviour is a timeline: a nonempty finite sequence of
tokens, each a value held for a real duration, that follows the variable's successor function and
duration constraints. Synchronization rules relate the start and end times of tokens through atoms:
a trigger rule asks, for every token of a given variable with a given value, for tokens satisfying
one of finitely many conjunctions of atoms, and a trigger-less rule asks for such tokens once. Under
the future semantics, the tokens that a trigger rule asks for start no earlier than the trigger
token. A future plan of a domain, a finite set of state variables with a finite set of rules, gives
each state variable a timeline so that every rule holds, trigger rules under the future semantics.

Domains are finite data. The state variables of a domain are numbered by their positions in its
list of state variables, the values of a state variable with `m` values are `0, …, m - 1`, token
names are natural numbers, and interval endpoints are natural numbers or `∞`; an interval stands
for a set of nonnegative reals, empty when its right endpoint is below its left one, or equal to it
with an endpoint excluded, as in `[a, a[`. Each structure is coded through the tuple of its fields
(`Atom` through a sum of tuples, `TimeEvent` through `Bool`), on top of Mathlib's primitive
recursive codings (`Primcodable`) of natural numbers, Booleans, options, products, sums and
lists.

## Main definitions

* `Intv`, `Intv.toSet`, `Intv.InZeroInf`: intervals with endpoints in `ℕ ∪ {∞}` and those of
  `Intv_(0,∞)`.
* `StateVar`, `Timeline`, `StateVar.IsTimeline`: state variables and their timelines.
* `Atom`, `ExistentialStatement`, `Rule`, `Domain`: the syntax of TP domains, and
  `Domain.WellFormed`, which asks that rules mention only the domain's variables and values and
  name no free token other than the trigger.
* `Rule.HoldsFuture`, `Domain.HasFuturePlan`: satisfaction of rules, trigger rules under the
  future semantics, and the existence of future plans.
* `Domain.IntervalsInZeroInf`: all intervals of a domain lie in `Intv_(0,∞)`.

## References

* [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of Future
  Timeline-based Planning over Dense Temporal Domains* (§2)][bozzelli2020undecidability]
* [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of future
  timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  §2)][bozzelli2019undecidability]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Planning.TimelineBased

/-! ### Intervals -/

/-- **Intervals with endpoints in $\mathbb{N} \cup \{\infty\}$.** An interval is given by its left
endpoint $a \in \mathbb{N}$, whether it contains $a$, its right endpoint
$b \in \mathbb{N} \cup \{\infty\}$, and whether it contains $b$, which does not matter when
$b = \infty$. Its set of reals is defined below, as the reals of an interval.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  §2)][bozzelli2019undecidability] -/
structure Intv where
  /-- The left endpoint $a$. -/
  left : ℕ
  /-- Whether the interval contains its left endpoint. -/
  leftClosed : Bool
  /-- The right endpoint $b$, possibly $\infty$. -/
  right : Option ℕ
  /-- Whether the interval contains its right endpoint, when that endpoint is finite. -/
  rightClosed : Bool

namespace Intv

/-- **The reals of an interval.** The interval with left endpoint $a$ and right endpoint $b$ is
the set of the reals $t$ with $a \le t$ if it contains $a$ and $a < t$ otherwise, and, when
$b \ne \infty$, with $t \le b$ if it contains $b$ and $t < b$ otherwise.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  §2)][bozzelli2019undecidability] -/
def toSet (I : Intv) : Set ℝ :=
  (if I.leftClosed then Set.Ici (I.left : ℝ) else Set.Ioi (I.left : ℝ)) ∩
    match I.right with
    | none => Set.univ
    | some b => if I.rightClosed then Set.Iic (b : ℝ) else Set.Iio (b : ℝ)

/-- **The intervals of $\mathit{Intv}_{(0,\infty)}$.** An interval lies in
$\mathit{Intv}_{(0,\infty)}$ when it is unbounded, that is, its right endpoint is $\infty$, or it
is left-closed with left endpoint $0$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  §2)][bozzelli2019undecidability] -/
def InZeroInf (I : Intv) : Prop :=
  I.right = none ∨ (I.leftClosed = true ∧ I.left = 0)

end Intv

/-! ### Syntax of TP domains -/

/-- **Time events of tokens.** A selector $e \in \{\mathsf{s}, \mathsf{e}\}$ picks the start time
$\mathsf{s}$ or the end time $\mathsf{e}$ of a token.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 2)][bozzelli2019undecidability] -/
inductive TimeEvent where
  /-- The start time $\mathsf{s}$. -/
  | start
  /-- The end time $\mathsf{e}$. -/
  | finish

/-- **State variables.** A state variable $x = (V_x, T_x, D_x)$ with the finite domain
$V_x = \{0, \dots, m - 1\}$ is given by the list $D_x(0), \dots, D_x(m - 1)$, of length $m$, of
the intervals of its duration constraint $D_x : V_x \to \mathit{Intv}$, and by a list of pairs of
natural numbers that gives its successor function $T_x : V_x \to 2^{V_x}$: $T_x(v)$ is the set of
the $u \in V_x$ such that $(v, u)$ is in the list.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 1)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 1)][bozzelli2019undecidability] -/
structure StateVar where
  /-- The intervals $D_x(0), \dots, D_x(m - 1)$. -/
  dur : List Intv
  /-- The pairs $(v, u)$ that give the successor function: $T_x(v)$ is the set of the
  $u \in V_x$ such that $(v, u)$ is in this list. -/
  next : List (ℕ × ℕ)

/-- **Quantifiers.** A quantifier $o[x = v]$ consists of a token name $o$, a state variable $x$,
given by its index in the list of state variables of a domain, and a value $v$, all natural
numbers.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definitions 3 and 4)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definitions 3 and 4)][bozzelli2019undecidability] -/
structure Quantifier where
  /-- The token name $o$. -/
  name : ℕ
  /-- The index $x$ of the state variable. -/
  var : ℕ
  /-- The value $v$. -/
  value : ℕ

/-- **Atoms.** An atom is an interval atom $o_1 \le^{e_1, e_2}_I o_2$ or a time-point atom
$o \le^{e}_I n$ or $n \le^{e}_I o$, where $o_1$, $o_2$ and $o$ are token names, the selectors
$e_1$, $e_2$ and $e$ pick start or end times, $I$ is an interval and $n$ is a natural number.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 2)][bozzelli2019undecidability] -/
inductive Atom where
  /-- The interval atom $o_1 \le^{e_1, e_2}_I o_2$. -/
  | interval (o₁ : ℕ) (e₁ : TimeEvent) (o₂ : ℕ) (e₂ : TimeEvent) (I : Intv)
  /-- The time-point atom $o \le^{e}_I n$. -/
  | leConst (o : ℕ) (e : TimeEvent) (n : ℕ) (I : Intv)
  /-- The time-point atom $n \le^{e}_I o$. -/
  | constLe (n o : ℕ) (e : TimeEvent) (I : Intv)

/-- **Existential statements.** An existential statement
$\exists o_1[x_1 = v_1] \cdots \exists o_k[x_k = v_k].\, \mathcal{C}$ is given by the list of its
quantifiers $o_j[x_j = v_j]$ and the list of the atoms of the conjunction $\mathcal{C}$. That each
$x_j$ is a state variable of the domain and $v_j \in V_{x_j}$ is not part of this structure:
well-formedness of the domain, defined below, asks it.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 3)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 3)][bozzelli2019undecidability] -/
structure ExistentialStatement where
  /-- The quantifiers $o_1[x_1 = v_1], \dots, o_k[x_k = v_k]$. -/
  quantifiers : List Quantifier
  /-- The atoms of the conjunction $\mathcal{C}$. -/
  atoms : List Atom

/-- **Synchronization rules.** A synchronization rule is a trigger rule
$o_0[x_0 = v_0] \to \mathcal{E}_1 \lor \dots \lor \mathcal{E}_k$, given by its trigger
$o_0[x_0 = v_0]$ and its existential statements $\mathcal{E}_1, \dots, \mathcal{E}_k$, or a
trigger-less rule $\top \to \mathcal{E}_1 \lor \dots \lor \mathcal{E}_k$, given by the absence
of a trigger and its existential statements. That $x_0$ is a state variable of the domain
with $v_0 \in V_{x_0}$, and the conditions on free token names, are not part of this structure:
well-formedness of the domain, defined below, asks them.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 4)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 4)][bozzelli2019undecidability] -/
structure Rule where
  /-- The trigger $o_0[x_0 = v_0]$, absent for a trigger-less rule. -/
  trigger : Option Quantifier
  /-- The existential statements $\mathcal{E}_1, \dots, \mathcal{E}_k$. -/
  disjuncts : List ExistentialStatement

/-- **TP domains.** A TP domain $(SV, R)$ is given by the list of its state variables, the state
variable with index $x$ being the entry at position $x$, and the list of its synchronization
rules. That its rules mention only its state variables and their values, and that each leaves
free no token name other than its own trigger's (Definitions 3 and 4), is not part of this
structure: well-formedness of the domain, defined below, asks it.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 6)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 6)][bozzelli2019undecidability] -/
structure Domain where
  /-- The state variables. -/
  vars : List StateVar
  /-- The synchronization rules. -/
  rules : List Rule

/-! ### Timelines -/

/-- **Sequences of tokens.** A finite sequence of tokens, each a pair $(v, d)$ of a value
$v \in \mathbb{N}$ and a real duration $d$, is the list of its tokens. The timelines of a state
variable are the sequences of tokens singled out below, as timelines of a state variable.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 1)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 1)][bozzelli2019undecidability] -/
abbrev Timeline := List (ℕ × ℝ)

/-- **Start and end times of tokens.** In a sequence of tokens $(v_0, d_0) \cdots (v_n, d_n)$,
token $i$ starts at $s(i) = d_0 + \dots + d_{i-1}$, so that $s(0) = 0$, and ends at
$e(i) = d_0 + \dots + d_i$; at a position beyond the last token, both are the sum of all the
durations.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 1)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 1)][bozzelli2019undecidability] -/
def Timeline.time (π : Timeline) : TimeEvent → ℕ → ℝ
  | .start, i => ((π.take i).map Prod.snd).sum
  | .finish, i => ((π.take (i + 1)).map Prod.snd).sum

/-- **Timelines of a state variable.** A sequence of tokens $(v_0, d_0) \cdots (v_n, d_n)$ is a
timeline of the state variable $x$ when it is nonempty, each value $v_i$ lies in $V_x$ with
$d_i \in D_x(v_i)$, and $v_{i+1} \in T_x(v_i)$ for all $i < n$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 1)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 1)][bozzelli2019undecidability] -/
def StateVar.IsTimeline (x : StateVar) (π : Timeline) : Prop :=
  π ≠ [] ∧ (∀ t ∈ π, ∃ I : Intv, x.dur[t.1]? = some I ∧ t.2 ∈ I.toSet) ∧
    π.IsChain fun t t' ↦ (t.1, t'.1) ∈ x.next

/-! ### Satisfaction of rules under the future semantics -/

/-- **Assignments of tokens to token names.** For a domain $P$ and a family
$(\tau_x)_{x \in \mathbb{N}}$ of sequences of tokens, $\tau_x$ standing for the timeline of the
state variable with index $x$, an assignment $\lambda : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$
maps every token name $o$ to a token $\lambda(o) = (x, i)$: $x$ is the index of a state variable
of $P$ and $i$ is a position of $\tau_x$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 2)][bozzelli2019undecidability] -/
def Domain.IsAssignment (P : Domain) (tl : ℕ → Timeline) (asg : ℕ → ℕ × ℕ) : Prop :=
  ∀ o, (asg o).1 < P.vars.length ∧ (asg o).2 < (tl (asg o).1).length

/-- **Times of named tokens.** For a family $(\tau_x)_{x \in \mathbb{N}}$ of sequences of tokens
and an assignment $\lambda : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$, the time
$e(\lambda(o))$ of the token name $o$ for the selector $e$ is the start or end time, as $e$
selects, of token $i$ of $\tau_x$, where $\lambda(o) = (x, i)$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 2)][bozzelli2019undecidability] -/
def eventTime (tl : ℕ → Timeline) (asg : ℕ → ℕ × ℕ) (e : TimeEvent) (o : ℕ) : ℝ :=
  (tl (asg o).1).time e (asg o).2

/-- **Satisfaction of atoms.** For a family $(\tau_x)_{x \in \mathbb{N}}$ of sequences of tokens
and an assignment $\lambda : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$, the interval atom
$o_1 \le^{e_1, e_2}_I o_2$ holds when $e_2(\lambda(o_2)) - e_1(\lambda(o_1)) \in I$, the
time-point atom $o \le^{e}_I n$ holds when $n - e(\lambda(o)) \in I$, and the time-point atom
$n \le^{e}_I o$ holds when $e(\lambda(o)) - n \in I$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 2)][bozzelli2019undecidability] -/
def Atom.Holds (tl : ℕ → Timeline) (asg : ℕ → ℕ × ℕ) : Atom → Prop
  | .interval o₁ e₁ o₂ e₂ I => eventTime tl asg e₂ o₂ - eventTime tl asg e₁ o₁ ∈ I.toSet
  | .leConst o e n I => (n : ℝ) - eventTime tl asg e o ∈ I.toSet
  | .constLe n o e I => eventTime tl asg e o - n ∈ I.toSet

/-- **Satisfaction of existential statements.** For a family $(\tau_x)_{x \in \mathbb{N}}$ of
sequences of tokens, an assignment $\lambda : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$
satisfies the existential statement
$\exists o_1[x_1 = v_1] \cdots \exists o_k[x_k = v_k].\, \mathcal{C}$ when it is consistent with
it, that is, for each quantifier $o_j[x_j = v_j]$ the token $\lambda(o_j)$ is a token $(x_j, i)$
whose value in $\tau_{x_j}$ is $v_j$, and every atom of $\mathcal{C}$ holds.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 3)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 3)][bozzelli2019undecidability] -/
def ExistentialStatement.Holds (tl : ℕ → Timeline) (asg : ℕ → ℕ × ℕ)
    (E : ExistentialStatement) : Prop :=
  (∀ q ∈ E.quantifiers, (asg q.name).1 = q.var ∧
      ((tl q.var)[(asg q.name).2]?).map Prod.fst = some q.value) ∧
    ∀ a ∈ E.atoms, a.Holds tl asg

/-- **Satisfaction of rules, trigger rules under the future semantics.** For a domain $P$ and a
family $(\tau_x)_{x \in \mathbb{N}}$ of sequences of tokens, $\tau_x$ standing for the timeline of
the state variable with index $x$: a trigger-less rule
$\top \to \mathcal{E}_1 \lor \dots \lor \mathcal{E}_k$ holds when some assignment of tokens to
token names, as defined above for $P$, satisfies some $\mathcal{E}_j$; a
trigger rule $o_0[x_0 = v_0] \to \mathcal{E}_1 \lor \dots \lor \mathcal{E}_k$ holds under the
future semantics when for every position $i$ of $\tau_{x_0}$ whose token has value $v_0$ some
assignment $\lambda$ with $\lambda(o_0) = (x_0, i)$ satisfies some $\mathcal{E}_j$ and every
token $\lambda(o)$ named by a quantifier $o[x = v]$ of that $\mathcal{E}_j$ starts no earlier
than $\lambda(o_0)$. For $k = 0$ the disjunction is empty, hence false.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definitions 5 and 6)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definitions 5 and 6)][bozzelli2019undecidability] -/
def Rule.HoldsFuture (P : Domain) (tl : ℕ → Timeline) (R : Rule) : Prop :=
  match R.trigger with
  | none => ∃ E ∈ R.disjuncts, ∃ asg : ℕ → ℕ × ℕ, P.IsAssignment tl asg ∧ E.Holds tl asg
  | some q => ∀ i, ((tl q.var)[i]?).map Prod.fst = some q.value →
      ∃ E ∈ R.disjuncts, ∃ asg : ℕ → ℕ × ℕ, P.IsAssignment tl asg ∧ asg q.name = (q.var, i) ∧
        E.Holds tl asg ∧ ∀ q' ∈ E.quantifiers,
          eventTime tl asg .start q.name ≤ eventTime tl asg .start q'.name

/-- **Existence of a future plan.** A domain $P$ has a future plan when there is a family
$(\tau_x)_{x \in \mathbb{N}}$ of sequences of tokens such that $\tau_x$ is a timeline of the state
variable with index $x$, as defined above, for every state variable of $P$, the other entries
being unconstrained, and every rule of $P$ holds, trigger rules under the future semantics, as
defined above.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2.1, after
  Definition 6)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2.1, after
  Definition 6)][bozzelli2019undecidability] -/
def Domain.HasFuturePlan (P : Domain) : Prop :=
  ∃ tl : ℕ → Timeline, (∀ (x : ℕ) (X : StateVar), P.vars[x]? = some X → X.IsTimeline (tl x)) ∧
    ∀ R ∈ P.rules, R.HoldsFuture P tl

/-! ### Well-formed domains and intervals in `Intv_(0,∞)` -/

/-- **Quantifiers of a domain.** A quantifier $o[x = v]$ is a quantifier of the domain $P$ when
$x$ is the index of a state variable of $P$ and $v$ lies in the domain $V_x$ of that state
variable.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definitions 3 and 4)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definitions 3 and 4)][bozzelli2019undecidability] -/
def Domain.IsQuantifier (P : Domain) (q : Quantifier) : Prop :=
  ∃ X : StateVar, P.vars[q.var]? = some X ∧ q.value < X.dur.length

/-- **Token names of an atom.** The token names of the atom $o_1 \le^{e_1, e_2}_I o_2$ are $o_1$
and $o_2$, and the token name of each of the atoms $o \le^{e}_I n$ and $n \le^{e}_I o$ is $o$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 2)][bozzelli2019undecidability] -/
def Atom.names : Atom → List ℕ
  | .interval o₁ _ o₂ _ _ => [o₁, o₂]
  | .leConst o _ _ _ => [o]
  | .constLe _ o _ _ => [o]

/-- **Interval of an atom.** The interval of each of the atoms $o_1 \le^{e_1, e_2}_I o_2$,
$o \le^{e}_I n$ and $n \le^{e}_I o$ is $I$.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definition 2)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definition 2)][bozzelli2019undecidability] -/
def Atom.intv : Atom → Intv
  | .interval _ _ _ _ I => I
  | .leConst _ _ _ I => I
  | .constLe _ _ _ I => I

/-- **Well-formed domains.** A domain $P$ is well formed when, in each of its rules, the trigger,
if any, and every quantifier of every existential statement $\mathcal{E}$ are quantifiers of $P$,
as defined above, and every token name of every atom of $\mathcal{E}$ is the token name of
a quantifier of $\mathcal{E}$ or of the trigger: only the trigger's token name $o_0$ may occur
free in a trigger rule, and no token name occurs free in a trigger-less rule.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains*
  (Definitions 3 and 4)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1,
  Definitions 3 and 4)][bozzelli2019undecidability] -/
def Domain.WellFormed (P : Domain) : Prop :=
  ∀ R ∈ P.rules, (∀ q ∈ R.trigger, P.IsQuantifier q) ∧
    ∀ E ∈ R.disjuncts, (∀ q ∈ E.quantifiers, P.IsQuantifier q) ∧
      ∀ a ∈ E.atoms, ∀ o ∈ a.names,
        (∃ q ∈ E.quantifiers, q.name = o) ∨ ∃ q ∈ R.trigger, q.name = o

/-- **Domains with intervals in $\mathit{Intv}_{(0,\infty)}$.** All intervals of a domain lie in
$\mathit{Intv}_{(0,\infty)}$ when the intervals $D_x(v)$ of the duration constraints of all its
state variables $x$ and the intervals of all atoms of all existential statements of all its rules
lie in $\mathit{Intv}_{(0,\infty)}$, as defined above.

Sources:
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  Future Timeline-based Planning over Dense Temporal Domains* (§2 and
  Theorem 1)][bozzelli2020undecidability]
- [Laura Bozzelli, Alberto Molinari, Angelo Montanari and Adriano Peron, *Undecidability of
  future timeline-based planning over dense temporal domains* (arXiv:1904.09184v1, §2 and
  Theorem 7)][bozzelli2019undecidability] -/
def Domain.IntervalsInZeroInf (P : Domain) : Prop :=
  (∀ X ∈ P.vars, ∀ I ∈ X.dur, I.InZeroInf) ∧
    ∀ R ∈ P.rules, ∀ E ∈ R.disjuncts, ∀ a ∈ E.atoms, a.intv.InZeroInf

/-! ### Coding of domains -/

/-- **Intervals as tuples.** The bijection between intervals and
$\mathbb{N} \times \{\mathrm{false}, \mathrm{true}\} \times (\mathbb{N} \cup \{\infty\}) \times
\{\mathrm{false}, \mathrm{true}\}$ that sends an interval to its left endpoint, whether it contains
it, its right endpoint, possibly $\infty$, and whether it contains it.

Source: derived here. -/
def Intv.equivProd : Intv ≃ ℕ × Bool × Option ℕ × Bool where
  toFun I := (I.left, I.leftClosed, I.right, I.rightClosed)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableIntv : Primcodable Intv :=
  Primcodable.ofEquiv _ Intv.equivProd

/-- **Time events as Booleans.** The bijection between time events and Booleans that sends the
start time to false and the end time to true.

Source: derived here. -/
def TimeEvent.equivBool : TimeEvent ≃ Bool where
  toFun
    | .start => false
    | .finish => true
  invFun
    | false => .start
    | true => .finish
  left_inv
    | .start => rfl
    | .finish => rfl
  right_inv
    | false => rfl
    | true => rfl

instance instPrimcodableTimeEvent : Primcodable TimeEvent :=
  Primcodable.ofEquiv _ TimeEvent.equivBool

/-- **Quantifiers as triples.** The bijection between quantifiers $o[x = v]$ and triples of
natural numbers that sends $o[x = v]$ to $(o, x, v)$.

Source: derived here. -/
def Quantifier.equivProd : Quantifier ≃ ℕ × ℕ × ℕ where
  toFun q := (q.name, q.var, q.value)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableQuantifier : Primcodable Quantifier :=
  Primcodable.ofEquiv _ Quantifier.equivProd

/-- **Atoms as tagged tuples.** The bijection between atoms and the disjoint union of three sets
of tuples, one for each kind of atom, that sends $o_1 \le^{e_1, e_2}_I o_2$ to
$(o_1, e_1, o_2, e_2, I)$ in the first set, $o \le^{e}_I n$ to $(o, e, n, I)$ in the second and
$n \le^{e}_I o$ to $(n, o, e, I)$ in the third.

Source: derived here. -/
def Atom.equivSum : Atom ≃ (ℕ × TimeEvent × ℕ × TimeEvent × Intv) ⊕
    (ℕ × TimeEvent × ℕ × Intv) ⊕ (ℕ × ℕ × TimeEvent × Intv) where
  toFun
    | .interval o₁ e₁ o₂ e₂ I => .inl (o₁, e₁, o₂, e₂, I)
    | .leConst o e n I => .inr (.inl (o, e, n, I))
    | .constLe n o e I => .inr (.inr (n, o, e, I))
  invFun
    | .inl (o₁, e₁, o₂, e₂, I) => .interval o₁ e₁ o₂ e₂ I
    | .inr (.inl (o, e, n, I)) => .leConst o e n I
    | .inr (.inr (n, o, e, I)) => .constLe n o e I
  left_inv
    | .interval .. => rfl
    | .leConst .. => rfl
    | .constLe .. => rfl
  right_inv
    | .inl (_, _, _, _, _) => rfl
    | .inr (.inl (_, _, _, _)) => rfl
    | .inr (.inr (_, _, _, _)) => rfl

instance instPrimcodableAtom : Primcodable Atom :=
  Primcodable.ofEquiv _ Atom.equivSum

/-- **Existential statements as pairs.** The bijection between existential statements and pairs
of lists that sends an existential statement to the list of its quantifiers and the list of its
atoms.

Source: derived here. -/
def ExistentialStatement.equivProd : ExistentialStatement ≃ List Quantifier × List Atom where
  toFun E := (E.quantifiers, E.atoms)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableExistentialStatement : Primcodable ExistentialStatement :=
  Primcodable.ofEquiv _ ExistentialStatement.equivProd

/-- **Synchronization rules as pairs.** The bijection between synchronization rules and pairs of
an optional trigger and a list of existential statements that sends a rule to its trigger, or to
a value marking that the rule has no trigger, and to the list of its existential statements.

Source: derived here. -/
def Rule.equivProd : Rule ≃ Option Quantifier × List ExistentialStatement where
  toFun R := (R.trigger, R.disjuncts)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableRule : Primcodable Rule :=
  Primcodable.ofEquiv _ Rule.equivProd

/-- **State variables as pairs.** The bijection between state variables and pairs of lists that
sends a state variable to the list of the intervals of its duration constraint and its list of
pairs giving the successor function.

Source: derived here. -/
def StateVar.equivProd : StateVar ≃ List Intv × List (ℕ × ℕ) where
  toFun x := (x.dur, x.next)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableStateVar : Primcodable StateVar :=
  Primcodable.ofEquiv _ StateVar.equivProd

/-- **TP domains as pairs.** The bijection between TP domains and pairs of lists that sends a
domain to the list of its state variables and the list of its synchronization rules.

Source: derived here. -/
def Domain.equivProd : Domain ≃ List StateVar × List Rule where
  toFun P := (P.vars, P.rules)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableDomain : Primcodable Domain :=
  Primcodable.ofEquiv _ Domain.equivProd

end Cslib.Planning.TimelineBased

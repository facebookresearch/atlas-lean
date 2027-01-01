/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NA.EncodedNFA
public import CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode

/-!
# String constraints with concatenation and transducers

Let `α` be a finite alphabet and `V` a type of string variables. A relational constraint is a
finite conjunction of atoms `y = x₁ ⋯ xₙ`, `y = w` with a constant word `w`, and `R(x, y)` with a
relation `R` given by a transducer. A regular constraint is a Boolean combination of atoms `P(x)`
with the language `P` of a finite automaton. A string constraint is the conjunction of the two, and
it is satisfiable when some assignment of words to the variables makes it true.

Constraints are explicit data, the input of the satisfiability problem. Words are lists of letters.
An automaton is given by its lists of initial states, final states and transitions, and a transducer
by its number of states, its initial state and its lists of final states and transitions.

## Main definitions

* `EncodedTransducer`, `EncodedTransducer.toWordTransducer`: a transducer given by explicit lists,
  and the `Cslib.Automata.WordTransducer` that it encodes.
* `RelationalAtom`, `RegularConstraint`, `StringConstraint`: the syntax of the constraints.
* `RelationalAtom.Holds`, `RegularConstraint.Holds`, `StringConstraint.IsSolution`: the semantics.
* `StringConstraint.Satisfiable`: the satisfiability problem.

## Main results

* `RelationalAtom.exists_holds_concat_iff`: two atoms `z = x₁ ⋯ xₙ` and `z = y₁ ⋯ yₘ` with a fresh
  variable `z` express the word equation `x₁ ⋯ xₙ = y₁ ⋯ yₘ`.

## Implementation notes

The automata of regular constraints are `Cslib.Automata.EncodedNFA`s with an empty list of ε-moves.
Every string variable has a value under an assignment, whether or not the constraint mentions it.
The constraints of `CSLibExt.AutomatedReasoning.StringConstraints.Syntax` are a different language:
positive combinations of equations, memberships and length bounds on terms, with letter-to-word
morphisms in place of transducers.

## References

* A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for
  analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of
  Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version
  arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
  Section 3.2 (the problem SATISFIABILITY).
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.StringConstraints

open Cslib.Automata

variable {α V : Type*}

/-- **Encoded word transducer.** For alphabets $A$ and $B$, a transducer from words over $A$ to
words over $B$ given by explicit data: a number $n \ge 1$ of states, which are $0, \dots, n - 1$;
one initial state; a finite list of final states; and a finite list of transitions
$(p, (u, v), q)$, which lead from the state $p$ to the state $q$, read the word $u$ over $A$ and
write the word $v$ over $B$. Either word may be empty.

Source: introduced here, as explicit data for the transducers of the string constraints of
A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a logic for
analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on Principles of
Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full version
arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and Section 3.2
(the problem SATISFIABILITY). -/
structure EncodedTransducer (A B : Type*) where
  /-- The number of states, which are `0, …, states - 1`. -/
  states : ℕ
  /-- The initial state. -/
  start : Fin states
  /-- The final states. -/
  accept : List (Fin states)
  /-- The transitions `(p, (u, v), q)`; either word may be empty. -/
  trans : List (Fin states × (FreeMonoid A × FreeMonoid B) × Fin states)

/-- **Word transducer of an encoded transducer.** For finite alphabets $A$ and $B$, an encoded
transducer $T$ from words over $A$ to words over $B$ denotes the word-labelled transducer with the
states and the initial state of $T$, whose final states and whose transitions are those listed in
$T$.

Source: introduced here. -/
def EncodedTransducer.toWordTransducer {A B : Type*} [Finite A] [Finite B]
    (T : EncodedTransducer A B) : WordTransducer (Fin T.states) A B :=
  .ofEdgeList T.start {q | q ∈ T.accept} T.trans

/-- **Atomic relational string constraint.** For an alphabet $\alpha$ and a set $V$ of string
variables, one of the atoms

- $y = x_1 \cdots x_n$ for $n \ge 0$ and variables $y, x_1, \dots, x_n$, not necessarily distinct;
- $y = w$ for a variable $y$ and a constant word $w$ over $\alpha$;
- $R(x, y)$ for variables $x$ and $y$, possibly equal, and a relation $R$ between words over
  $\alpha$ given by an encoded transducer.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
inductive RelationalAtom (α V : Type*) where
  /-- The atom `y = x₁ ⋯ xₙ`. -/
  | concat (y : V) (xs : List V)
  /-- The atom `y = w` for a constant word `w`. -/
  | const (y : V) (w : List α)
  /-- The atom `R(x, y)` for the relation `R` realized by `T`. -/
  | transduce (T : EncodedTransducer α α) (x y : V)

/-- **Regular string constraint.** For an alphabet $\alpha$ and a set $V$ of string variables, a
Boolean combination, by negation, conjunction and disjunction, of atoms $P(x)$, where $x$ is a
variable and $P$ is the language of a nondeterministic finite automaton over $\alpha$. The automaton
is given by finite lists of its initial states, final states and letter-labelled transitions, and
has no ε-moves.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
inductive RegularConstraint (α V : Type*) where
  /-- The atom `P(x)` for the language `P` of `N`, which has no ε-moves. -/
  | mem (x : V) (N : EncodedNFA α) (noEps : N.eps = [])
  /-- Negation. -/
  | not (ψ : RegularConstraint α V)
  /-- Conjunction. -/
  | and (ψ χ : RegularConstraint α V)
  /-- Disjunction. -/
  | or (ψ χ : RegularConstraint α V)

/-- **Syntax of string constraints with transducers.** For an alphabet $\alpha$ and a set $V$ of
string variables, a string constraint is the conjunction of a relational constraint and a regular
constraint. The relational constraint is a finite conjunction, possibly empty, of atoms
$y = x_1 \cdots x_n$, $y = w$ for a constant word $w$, and $R(x, y)$ for a relation $R$ given by an
encoded transducer. The regular constraint is a Boolean combination of atoms $P(x)$ for the language
$P$ of a nondeterministic finite automaton without ε-moves.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
structure StringConstraint (α V : Type*) where
  /-- The atoms of the relational constraint. -/
  relational : List (RelationalAtom α V)
  /-- The regular constraint. -/
  regular : RegularConstraint α V

/-- **Satisfaction of an atomic relational string constraint.** Let $\iota$ assign a word over a
finite alphabet to every variable. It satisfies the atom

- $y = x_1 \cdots x_n$ when $\iota(y) = \iota(x_1) \cdots \iota(x_n)$, which is the empty word if
  $n = 0$;
- $y = w$ when $\iota(y) = w$;
- $R(x, y)$ when $(\iota(x), \iota(y)) \in R$, that is, when some path of transitions of the encoded
  transducer from its initial state to a final state reads words that concatenate to $\iota(x)$ and
  writes words that concatenate to $\iota(y)$.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
def RelationalAtom.Holds [Finite α] (ι : V → List α) : RelationalAtom α V → Prop
  | .concat y xs => ι y = xs.flatMap ι
  | .const y w => ι y = w
  | .transduce T x y =>
    FreeMonoid.ofList (ι y) ∈ T.toWordTransducer.realized (FreeMonoid.ofList (ι x))

/-- **Satisfaction of a regular string constraint.** Let $\iota$ assign a word to every variable. It
satisfies the atom $P(x)$ when $\iota(x) \in P$, a negation when it does not satisfy the negated
constraint, a conjunction when it satisfies both parts, and a disjunction when it satisfies at least
one part.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
def RegularConstraint.Holds (ι : V → List α) : RegularConstraint α V → Prop
  | .mem x N _ => ι x ∈ N.language
  | .not ψ => ¬ ψ.Holds ι
  | .and ψ χ => ψ.Holds ι ∧ χ.Holds ι
  | .or ψ χ => ψ.Holds ι ∨ χ.Holds ι

/-- **Solution of a string constraint with transducers.** Let $\iota$ assign a word over a finite
alphabet to every variable. It is a solution of a string constraint when it satisfies every
relational atom and makes the regular Boolean formula true.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
def StringConstraint.IsSolution [Finite α] (φ : StringConstraint α V) (ι : V → List α) : Prop :=
  (∀ a ∈ φ.relational, a.Holds ι) ∧ φ.regular.Holds ι

/-- **String constraints with concatenation and transducers.** For a finite alphabet $\alpha$ and
string variables $V$, a string constraint $\varphi$ is satisfiable if it has a solution: an
assignment $\iota : V \to \alpha^*$ that satisfies every relational atom and makes the regular
Boolean formula true.

The relational constraint is a finite conjunction of atoms $y = x_1 \cdots x_n$ with $n \ge 0$,
$y = w$ for a constant word $w$, and $R(x, y)$ for the relation $R$ realized by a transducer. The
regular constraint is a Boolean combination of atoms $P(x)$ for the language $P$ of a
nondeterministic finite automaton without ε-moves. A word is given by its letters, an automaton by
its lists of initial states, final states and transitions, and a transducer by its number of states,
its initial state and its lists of final states and transitions.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). -/
def StringConstraint.Satisfiable [Finite α] (φ : StringConstraint α V) : Prop :=
  ∃ ι, φ.IsSolution ι

/-- **Word equations through a fresh variable.** Let $x_1, \dots, x_n$ and $y_1, \dots, y_m$ be two
finite lists of string variables, either of which may be empty, let $z$ be a variable that occurs in
neither list, and let $\iota$ assign a word over a finite alphabet to every variable. Then
$\iota(x_1) \cdots \iota(x_n) = \iota(y_1) \cdots \iota(y_m)$ if and only if some assignment that
agrees with $\iota$ on every variable other than $z$ satisfies both atoms $z = x_1 \cdots x_n$ and
$z = y_1 \cdots y_m$.

Source: A. W. Lin and P. Barceló, *String solving with word equations and transducers: towards a
logic for analysing mutation XSS*, Proceedings of the 43rd ACM SIGPLAN-SIGACT Symposium on
Principles of Programming Languages (POPL 2016), pp. 123–136, doi:10.1145/2837614.2837641; full
version arXiv:1511.01633v1: Section 3.1, Definitions 1–3 and the satisfaction clauses 1–4, and
Section 3.2 (the problem SATISFIABILITY). The equivalence is formalized here. -/
theorem RelationalAtom.exists_holds_concat_iff [Finite α] (ι : V → List α) {z : V} {xs ys : List V}
    (hx : z ∉ xs) (hy : z ∉ ys) :
    (∃ κ : V → List α, (∀ v, v ≠ z → κ v = ι v) ∧ (RelationalAtom.concat z xs).Holds κ ∧
      (RelationalAtom.concat z ys).Holds κ) ↔ xs.flatMap ι = ys.flatMap ι := by
  classical
  have key : ∀ {κ : V → List α} {l : List V}, z ∉ l → (∀ v, v ≠ z → κ v = ι v) →
      l.flatMap κ = l.flatMap ι := fun hl hκ =>
    List.flatMap_congr fun v hv => hκ v fun h => hl (h ▸ hv)
  constructor
  · rintro ⟨κ, hκ, h₁, h₂⟩
    rw [← key hx hκ, ← key hy hκ]
    exact h₁.symm.trans h₂
  · intro h
    have hκ : ∀ v, v ≠ z → Function.update ι z (xs.flatMap ι) v = ι v := fun v hv =>
      Function.update_of_ne hv _ _
    refine ⟨Function.update ι z (xs.flatMap ι), hκ, ?_, ?_⟩
    · exact (Function.update_self ..).trans (key hx hκ).symm
    · exact (Function.update_self ..).trans (h.trans (key hy hκ).symm)

end Cslib.AutomatedReasoning.StringConstraints

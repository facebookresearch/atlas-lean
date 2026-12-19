/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# Rational relations and transducers

Rational relations and their presentation as set-valued word maps use the product of two
free monoids. Word-labelled transducers instead present a relation by accepting paths of a
CSLib `NA.FinAcc`: a label is a pair of whole words, either of which may be empty. Taking the
product of the labels along a path concatenates the words in order on each tape. No equivalence
between the algebraic and automata presentations is asserted here.

## References

* Jean Berstel, *Transductions and Context-Free Languages*, Teubner (1979), §§III.2–4, III.6,
  and IV.1 (rational subsets, relations, and transductions; whole-word labels, equations
  (6.1)–(6.2); partial rational functions).
-/

public section

namespace Cslib.Automata

open scoped Pointwise

universe u

variable {A B : Type*}

/-- **Rational relation.** For finite alphabets $A$ and $B$, the rational relations form the
least family of subsets of $A^* \times B^*$ containing every finite subset and closed under
binary union, pointwise product (componentwise concatenation), and taking the generated
submonoid (Kleene star, which includes the pair of empty words). The inductive rules generate
exactly that family. See Berstel, *Transductions and Context-Free Languages*, §§III.2–3. -/
inductive IsRationalRelation [Finite A] [Finite B] : Set (FreeMonoid A × FreeMonoid B) → Prop where
  | of_finite {R} : R.Finite → IsRationalRelation R
  | union {R S} : IsRationalRelation R → IsRationalRelation S → IsRationalRelation (R ∪ S)
  | mul {R S} : IsRationalRelation R → IsRationalRelation S → IsRationalRelation (R * S)
  | star {R} : IsRationalRelation R → IsRationalRelation (Submonoid.closure R : Set _)

variable [Finite A] [Finite B]

/-- **Rational transduction.** For finite alphabets $A$ and $B$, a transduction maps each input
word $x$ to a set $\tau(x)$ of output words. It is rational if its graph, the pairs $(x,y)$ with
$y \in \tau(x)$, is a rational relation. See Berstel, *Transductions and Context-Free Languages*,
§III.4. -/
def IsRationalTransduction (τ : FreeMonoid A → Set (FreeMonoid B)) : Prop :=
  IsRationalRelation {p | p.2 ∈ τ p.1}

/-- **Rational function.** A rational transduction between finite alphabets is a rational function
if every input word (including the empty word) has at most one output. It need not be defined
on every input. See Berstel, *Transductions and Context-Free Languages*, §IV.1. -/
def IsRationalFunction (τ : FreeMonoid A → Set (FreeMonoid B)) : Prop :=
  IsRationalTransduction τ ∧ ∀ x, (τ x).Subsingleton

/-- **Finite graphs give rational transductions.** A transduction between finite alphabets is
rational when its graph contains finitely many pairs of words. -/
theorem IsRationalTransduction.of_finite_graph {τ : FreeMonoid A → Set (FreeMonoid B)}
    (h : Set.Finite {p : FreeMonoid A × FreeMonoid B | p.2 ∈ τ p.1}) :
    IsRationalTransduction τ :=
  IsRationalRelation.of_finite h

/-- **Outputs of a rational function agree.** Two outputs of the same input to a rational
function must coincide; this does not assert that any output exists. -/
theorem IsRationalFunction.eq_of_mem {τ : FreeMonoid A → Set (FreeMonoid B)}
    (h : IsRationalFunction τ) {x : FreeMonoid A} {y z : FreeMonoid B}
    (hy : y ∈ τ x) (hz : z ∈ τ x) : y = z :=
  h.2 x hy hz

/-- **Finite word-labelled transducer.** For finite alphabets $A$, $B$ and a finite state type
$Q$, a transducer is a finite-word nondeterministic automaton over pairs of whole words, with
exactly one initial state and finitely many labelled edges. The automaton supplies the final
states and its path semantics. Either or both words of an edge label may be empty. See Berstel,
*Transductions and Context-Free Languages*, §III.6, equation (6.1). -/
structure WordTransducer (Q A B : Type*) [Finite Q] [Finite A] [Finite B] where
  /-- The underlying finite-word acceptor, with pairs of whole words as letters. -/
  automaton : NA.FinAcc Q (FreeMonoid A × FreeMonoid B)
  /-- There is exactly one initial state. -/
  unique_start : ∃! q, q ∈ automaton.start
  /-- There are only finitely many source/label/target triples. -/
  finite_edges : Set.Finite {e : Q × (FreeMonoid A × FreeMonoid B) × Q |
    automaton.Tr e.1 e.2.1 e.2.2}

namespace WordTransducer

variable {Q : Type*} [Finite Q]

/-- **Transduction realized by a finite word-labelled transducer.** The outputs on an input
word are those paired with it by the componentwise concatenation of the labels of an accepting
path. The empty path has label $(1,1)$ and is accepting exactly when the unique initial state
is final. See Berstel, *Transductions and Context-Free Languages*, §III.6, equation (6.2) and
the definition of $|T|$. -/
def realized (T : WordTransducer Q A B) (x : FreeMonoid A) : Set (FreeMonoid B) :=
  {y | ∃ labels, Acceptor.Accepts T.automaton labels ∧ labels.prod = (x, y)}

/-- **Characterization by accepting paths.** An output belongs to the realized transduction
exactly when there is a multistep transition from an initial state to a final state whose
list of labels has product equal to the given input and output. -/
theorem mem_realized_iff (T : WordTransducer Q A B) (x : FreeMonoid A) (y : FreeMonoid B) :
    y ∈ T.realized x ↔ ∃ s ∈ T.automaton.start, ∃ t ∈ T.automaton.accept,
      ∃ labels, T.automaton.MTr s labels t ∧ labels.prod = (x, y) := by
  constructor
  · rintro ⟨labels, ⟨s, hs, t, ht, hpath⟩, hprod⟩
    exact ⟨s, hs, t, ht, labels, hpath, hprod⟩
  · rintro ⟨s, hs, t, ht, labels, hpath, hprod⟩
    exact ⟨labels, ⟨s, hs, t, ht, hpath⟩, hprod⟩

/-- **Translation of lists of symbols.** When the input and output alphabets are in the same
universe, the upstream transducer interface takes the fibers of the realized transduction,
turning each list into the corresponding free-monoid word. -/
instance {A B : Type u} [Finite A] [Finite B] : Transducer (WordTransducer Q A B) A B where
  Translates T xs ys := FreeMonoid.ofList ys ∈ T.realized (FreeMonoid.ofList xs)

end WordTransducer

end Cslib.Automata

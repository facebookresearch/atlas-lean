# Henkin semantics for second-order logic

This node covers second-order logic with full and with Henkin semantics, and the contrast between
them.

In full semantics, second-order variables of arity $n$ range over all $n$-ary relations on the
domain. In a general model they range over a designated collection of relations of each arity; in the
cited survey, a Henkin model is a general model that satisfies all the axioms of second-order logic,
including the comprehension axiom schema and the axioms of choice. With respect to
Henkin models in this sense, a second-order sentence follows from the axioms exactly when it is true
in all Henkin models (Henkin), and the compactness theorem holds. With respect to full semantics, compactness fails and no
completeness theorem holds.

## Depends on

- [Interpreting a first-order language](../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Robinson's arithmetic Q](../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)
- [Satisfaction of an existential second-order sentence](../../TheoryOfComputation/computational-complexity/descriptive-complexity/fagin-s-theorem/fagin-esosat.md)
- [Monadic second-order logic over words](../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

- [Soundness and completeness for arbitrary languages](../first-order-logic/g-del-s-completeness-theorem/provable-iff-models-general.md)
- [Compactness theorem for first-order logic](../model-theory/compactness-theorem-for-first-order-logic.md)
- [The natural numbers are a model of Q](../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md)
- [Cantor's theorem: no surjection from a set onto its power set](../../SetTheory/sets-functions-relations/functions-composition-and-inverses/cantor-power-set.md)
- [The first-order theory of the natural numbers in the language of rings is undecidable](../proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/theory-of-the-natural-numbers-is-undecidable.md)

## Expansion

A sound expansion has separate pages for:

1. the syntax with relation variables of every finite arity, full semantics, and general and
   Henkin models, with comprehension and choice as explicit conditions on the collections (an
   arbitrary collection of subsets is not a Henkin model); a variant requiring comprehension only
   needs its own source;
2. soundness and completeness for Henkin models, and compactness for Henkin models;
3. the failure of compactness and of completeness for full semantics;
4. a first milestone for the monadic fragment: soundness and then Henkin completeness of a
   monadic second-order sequent calculus for collections of sets closed under the comprehension
   instances the calculus uses, with assignments landing in the admitted collection;
5. truth-preserving embeddings into general second-order logic of existential second-order logic
   and of monadic second-order logic on finite words, which are fragments with their own results.

Item 2 needs a faithful first-order interpretation. For each signature, the translations
of any set of sentences together with fixed background axioms must be satisfiable exactly
when the set has a Henkin model. Derivability from the second-order axioms must agree with
first-order derivability of the translated sentence from the background axioms.

For item 3 the missing results include:

- categoricity of second-order Peano arithmetic under full semantics: every model of Robinson's
  $Q$ with induction over all subsets of its domain is isomorphic to the standard natural numbers;
- a countable theory with a full model for each finite subtheory but none for the whole theory;
- failure of downward Löwenheim–Skolem: a sentence in a finite language with a full model but
  no countable full model;
- no sound and complete finitary calculus for full consequence from arbitrary premises, and
  no effective sound and complete calculus even for full validity without premises.

In item 5, the existential fragment includes sentences about nonempty finite graphs in which
quantified predicates range over sets of finite lists of vertices. The embedding must preserve
and reflect truth with free individual variables assigned vertex $0$, even when one predicate
occurs at several arities. The monadic embedding must preserve and reflect truth on every
finite word, including the empty word. Both comparisons use full semantics.

Items 4 and 5 are separate obligations; a survey of full versus Henkin semantics does not discharge
them.

## Sources

- J. Väänänen, *Second-order and higher-order logic*, Stanford Encyclopedia of Philosophy,
  substantive revision 31 August 2024, §5.1, §5.2, §7.3 and §9.1.
  <https://plato.stanford.edu/entries/logic-higher-order/>

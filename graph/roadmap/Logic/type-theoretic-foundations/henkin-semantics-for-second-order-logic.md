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

## Expansion

This node is still to be broken down. The syntax, the full semantics, general models and the failure of compactness for full
semantics have their own pages in [Second-order logic: syntax, full semantics and general models](second-order-logic-and-general-models/README.md).
A good expansion of what remains states and links:

1. the deductive system of second-order logic in full, from a source that states all its axioms, including the comprehension
   schema for functions, which the cited survey mentions without stating; with it, the definition of a Henkin model gets its own
   page;
2. soundness and completeness for Henkin models, proved through the translation of second-order logic with general models into
   many-sorted and then single-sorted first-order logic, as the survey describes;
3. compactness for Henkin models, as a later page resting on that completeness theorem;
4. a first milestone for the monadic fragment: soundness and then Henkin completeness of a
   monadic second-order sequent calculus for collections of sets closed under the comprehension
   instances the calculus uses, with assignments landing in the admitted collection;
5. truth-preserving embeddings into general second-order logic of existential second-order logic
   and of monadic second-order logic on finite words, which are fragments with their own results.

Items 4 and 5 are separate obligations; a survey of full versus Henkin semantics does not discharge
them. The failure of completeness for full semantics (the survey's Theorem 3, Hintikka 1955 and Montague 1963) is a cited
input here, not a page of this expansion.

## Depends on

- [Formulas of second-order logic](second-order-logic-and-general-models/second-order-formulas.md)
- [Full semantics of second-order logic](second-order-logic-and-general-models/full-semantics-of-second-order-logic.md)
- [General models of second-order logic and their satisfaction](second-order-logic-and-general-models/general-models-and-their-satisfaction.md)

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md), for the completeness of the first-order logic into which second-order logic with general models translates
- [Compactness theorem for first-order logic](../model-theory/compactness-theorem-for-first-order-logic.md), for compactness by the same translation

## Remarks

The statement's first two sentences on full semantics and general models stay in place because the Henkin models it defines are
general models of a kind and the second sentence refers back to the first; the full semantics is stated in
[Full semantics of second-order logic](second-order-logic-and-general-models/full-semantics-of-second-order-logic.md), general models
with their satisfaction in [General models of second-order logic and their satisfaction](second-order-logic-and-general-models/general-models-and-their-satisfaction.md),
and the failure of compactness for full semantics in the last sentence in [Failure of compactness for full second-order semantics](second-order-logic-and-general-models/failure-of-compactness-for-full-semantics.md).

The node's earlier Expansion read:

"A sound expansion has separate pages for:

1. the syntax with relation variables of every finite arity, full semantics, and general and
   Henkin models, with comprehension and choice as explicit conditions on the collections (an
   arbitrary collection of subsets is not a Henkin model); a variant requiring comprehension only
   needs its own source;
2. soundness and completeness for Henkin models, and compactness for Henkin models;
3. the failure of compactness and of completeness for full semantics;"

followed by items 4 and 5 and the closing sentence, which the Expansion above keeps.

## Sources

- J. Väänänen, *Second-order and higher-order logic*, Stanford Encyclopedia of Philosophy,
  substantive revision 31 August 2024, §5.1, §5.2, §7.3 and §9.1.
  <https://plato.stanford.edu/entries/logic-higher-order/>

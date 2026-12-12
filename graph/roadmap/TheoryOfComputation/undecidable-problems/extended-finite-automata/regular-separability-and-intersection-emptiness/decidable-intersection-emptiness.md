# Intersection emptiness is decidable for incrementing automata with pseudo-reset predicates

Given two incrementing automata over the same finite alphabet, suppose each acceptance predicate is
presented by a reset VASS over binary words: a counter value passes the test if it is the binary
value of an accepted word. There is an algorithm deciding whether the two incrementing automata
accept a word in common, and hence whether the intersection of their languages is empty.

## Proof idea

The authors write each language as a finite union of transducer images of unary predicate languages.
For each pair of images, composing one transduction with the inverse of the other leaves a rational
relation between two unary words. Its length formula, together with one predicate on each length,
gives a positive existential sentence. A common word exists if and only if at least one of these
sentences is true.

## Depends on

- [Incrementing automata over numerical predicates](incrementing-automata.md)
- [Numerical predicates presented by binary reset VASS](pseudo-reset-vass-predicates.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Unary transducer normal form for incrementing automata](unary-transducer-normal-form.md)
- [Elgot–Mezei composition theorem](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/elgot-mezei-composition-theorem.md)
- [Constructing length formulas for unary transducers](unary-length-formulas.md)
- [Decidability of positive existential arithmetic with pseudo-reset predicates](positive-existential-truth.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Theorem 4.1 and Lemma 4.11, pp. 51:6 and 51:8–51:9.

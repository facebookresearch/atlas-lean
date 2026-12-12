# Constructing length formulas for unary transducers

Given a transducer with a unary input tape and a unary output tape, the intersection algorithm needs
a positive existential arithmetic formula in the two word lengths. The construction in Lemma 4.11
uses a finite automaton on two letters: a transducer edge with output length $m$ and input length
$n$ contributes the label $b^m c^n$. To expand this step, extract the effective semilinear
description of the automaton's Parikh image and express its finite union of linear sets in
arithmetic. Keep the output and input coordinates in the order in which the predicates will test
them.

## Depends on

- [Rational relations and transducers](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)
- [Parikh image of a language](../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear sets of vectors](../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

- [Effective semilinearity of finite-automaton Parikh images](effective-semilinearity-of-automata.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, proof of Lemma 4.11, pp. 51:8–51:9 (application of Parikh’s theorem).

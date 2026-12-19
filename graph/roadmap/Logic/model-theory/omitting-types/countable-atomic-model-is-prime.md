# Countable atomic models of a complete theory are prime

Let $L$ be a first-order language with equality, $T$ a [complete $L$-theory](complete-first-order-theory.md), and $A$ a countable (nonempty, finite or countably infinite) [atomic model](atomic-model.md) of $T$.

Then $A$ is a *prime model* of $T$: for every nonempty model $B$ of $T$, there exists an elementary embedding $h \colon A \hookrightarrow_e B$.

Equivalently, if $A$ and $B$ are elementarily equivalent nonempty $L$-structures and $A$ is countable and atomic, then $A$ embeds elementarily into $B$. No countability assumption on $L$ is needed for this implication, and finite models $A$ are included.

## Depends on

- [Complete first-order theory](complete-first-order-theory.md)
- [Atomic model](atomic-model.md)

## Proof depends on

- [Expanding an atomic model by finitely many parameters stays atomic](atomic-expansion-by-finite-tuple.md)
- [Is Partial Elementary](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-partial-elementary-2.md)
- [Is Partial Elementary empty iff](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-partial-elementary-empty-iff.md)
- [Extension at an isolated type](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/exists-insert-of-is-isolated-2.md)
- [To Elementary Embedding](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/to-elementary-embedding.md)

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 9 (`syllabus_week_7.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_7.pdf), University of Amsterdam, Spring 2016, §1–§2, Proposition 9.4 and Theorem 9.5, p. 2 (any countable atomic $L$-structure embeds elementarily into every elementarily equivalent $L$-structure), and Definition 9.7 and Theorem 9.8, p. 3 (primality for complete theories).
- University of Oxford, [*C1.1: Model Theory*](https://courses.maths.ox.ac.uk/pluginfile.php/95259/mod_resource/content/1/MT.pdf), 24 October 2021, §7, Definition of prime model and Proposition 7.3, p. 55 (with proof; §7 fixes a countable language and an infinite model as standing hypotheses, which the forth proof of Proposition 7.3 does not use).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.3, Theorem 4.3.2, p. 25 (the sufficiency direction, stated there for countable languages with infinite models).

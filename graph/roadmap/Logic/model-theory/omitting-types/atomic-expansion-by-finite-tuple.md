# Expanding an atomic model by finitely many parameters stays atomic

Let $L$ be a first-order language with equality, $A$ a nonempty [atomic](atomic-model.md) $L$-structure, and $X \subseteq A$ a finite subset (equivalently, a finite tuple $\bar{a}$ of elements of $A$). Then the expansion $(A, a)_{a \in X}$ in the language $L_X$ obtained by adding constant symbols for the elements of $X$ is an atomic $L_X$-structure.

In particular, for every $m \in \mathbb{N}$ and every tuple $\bar{b} \in A^m$, the [complete $m$-type](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/tp-over.md) $\operatorname{tp}_A(\bar{b} / X)$ of $\bar{b}$ over $X$ is [isolated](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-isolated.md) in the space of complete $m$-types over $X$. The statement includes the degenerate cases $X = \emptyset$ and $m = 0$, and requires no countability assumption on $L$ or $A$.

## Depends on

- [Atomic model](atomic-model.md)
- [Tp Over](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/tp-over.md)
- [Is Isolated](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-isolated.md)

## Proof depends on

- [Is Isolated tp Over iff](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-isolated-tp-over-iff.md)

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 9 (`syllabus_week_7.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_7.pdf), University of Amsterdam, Spring 2016, §1, Proposition 9.2, pp. 1–2 (with proof).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.3, proof of Theorem 4.3.2, p. 25 (the $m = 1$ case: if $\varphi(x, \bar{y})$ isolates $\operatorname{tp}_A(a, \bar{a})$, then $\varphi(x, \bar{a})$ isolates $\operatorname{tp}_A(a / \bar{a})$).

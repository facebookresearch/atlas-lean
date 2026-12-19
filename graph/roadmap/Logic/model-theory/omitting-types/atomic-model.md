# Atomic model

Let $L$ be a first-order language with equality and $M$ a nonempty $L$-structure, with [complete theory](../../first-order-logic/theory-of-structure.md) $\operatorname{Th}(M)$.

The structure $M$ is *atomic* (an *atomic model* of $\operatorname{Th}(M)$, and of any complete $L$-theory $T$ it models) if for every $n \in \mathbb{N}$ and every tuple $\bar{a} \in M^n$, the [complete $n$-type](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/tp-over.md) $\operatorname{tp}_M(\bar{a})$ of $\bar{a}$ over $\emptyset$ is [isolated](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-isolated.md) in the Stone space $S_n(\operatorname{Th}(M))$. Equivalently, for every $n \in \mathbb{N}$ and every $\bar{a} \in M^n$, there exists an $L$-formula $\psi(\bar{x})$ satisfied by $\bar{a}$ in $M$ such that $\operatorname{Th}(M) \models \forall \bar{x}\, (\psi(\bar{x}) \to \varphi(\bar{x}))$ for every $L$-formula $\varphi(\bar{x})$ satisfied by $\bar{a}$ in $M$.

For $n = 0$, the space $S_0(\operatorname{Th}(M))$ is the singleton $\{\operatorname{Th}(M)\}$, so the condition for empty tuples holds automatically.

## Depends on

- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Tp Over](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/tp-over.md)
- [Is Isolated](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/is-isolated.md)

## Proof depends on

None.

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 9 (`syllabus_week_7.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_7.pdf), University of Amsterdam, Spring 2016, §1, Definition 9.1 and the unwinding paragraph following it, p. 1.
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.1, Definition 4.1.1(b), p. 18 ($S_0(T) = \{T\}$ for complete $T$), and §4.3, Definition 4.3.1, p. 25.
- University of Oxford, [*C1.1: Model Theory*](https://courses.maths.ox.ac.uk/pluginfile.php/95259/mod_resource/content/1/MT.pdf), 24 October 2021, §7 "Atomic models and $\aleph_0$-categoricity", p. 53 (defining an atomic model of a complete theory $T$ as one in which every $n$-tuple satisfies a principal formula).

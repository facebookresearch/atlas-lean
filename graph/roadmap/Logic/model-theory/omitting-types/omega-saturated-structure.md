# ω-saturated first-order structure

Let $L$ be a first-order language with equality and $M$ a nonempty $L$-structure.

The structure $M$ is *$\omega$-saturated* (also called *$\aleph_0$-saturated*) if for every finite subset $A \subseteq M$ and every [complete $1$-type](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/types-over.md) $p \in S_1^M(A)$ over $A$ (that is, every complete $1$-type of the [complete theory](../../first-order-logic/theory-of-structure.md) $\operatorname{Th}(M_A)$ of the expansion of $M$ by constant symbols for the elements of $A$), there exists an element $b \in M$ whose [complete type over $A$](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/tp-over.md) equals $p$, that is, $\operatorname{tp}_M(b / A) = p$.

No infiniteness assumption is imposed on $M$ and no countability assumption is imposed on $L$. In particular, $A = \emptyset$ is included among the finite subsets of $M$.

## Depends on

- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Types Over](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/types-over.md)
- [Tp Over](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/tp-over.md)

## Proof depends on

None.

## Sources

- D. Marker, [*Introduction to Model Theory*](https://library.slmath.org/books/Book39/files/marker.pdf), in *Model Theory, Algebra, and Geometry*, MSRI Publications Vol. 39, Cambridge University Press, 2000, pp. 15–35: §6, Definition 6.1, pp. 29–30 (for an infinite cardinal $\kappa$, taking $\kappa = \aleph_0$, with no infiniteness assumption on $M$).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.2, Definition 4.2.2, p. 23 (same definition for any infinite cardinal $\kappa$, with $\kappa = \aleph_0$).
- University of Oxford, [*C1.1: Model Theory*](https://courses.maths.ox.ac.uk/pluginfile.php/95259/mod_resource/content/1/MT.pdf), 24 October 2021, §8 "Countable saturated models", Definition of $\aleph_0$-saturated, p. 62.
- B. van den Berg, [*Model Theory 2015/2016*, Chapter 10 (`syllabus_week_8.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_8.pdf), University of Amsterdam, Spring 2016, §1, Definition 10.1, p. 1 (restricts the definition to infinite structures and states it for $1$-types finitely satisfiable in $M_A$; observation (4), p. 2, notes the equivalence between complete and partial types).

# Elementary extension realizing all 1-types over a structure

Let $L$ be a first-order language with equality (of arbitrary cardinality) and $M$ a nonempty $L$-structure.

Then there exist a nonempty $L$-structure $N$ and an elementary embedding $e \colon M \hookrightarrow_e N$ such that every [complete $1$-type over $M$](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/types-over.md) $p \in S_1^M(M)$ (that is, every complete $1$-type of $\operatorname{Th}(M_M)$) is [realized in $N$ along $e$](../categoricity-and-stability/saturated-models/is-realized-along.md): there exists $b \in N$ such that for every $L$-formula $\varphi(x, y_1, \dots, y_k)$ and parameters $a_1, \dots, a_k \in M$, if $\varphi(x, a_1, \dots, a_k) \in p$ then $N \models \varphi(b, e(a_1), \dots, e(a_k))$.

Equivalently, for every subset $A \subseteq M$ (including $A = \emptyset$), every complete $1$-type $p \in S_1^M(A)$ is realized in $N$ along $e|_A$. No cardinality bound is imposed on $N$ or on the space of $1$-types over $M$, and finite structures $M$ are included.

## Depends on

- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Types Over](../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/types-over.md)
- [Is Realized Along](../categoricity-and-stability/saturated-models/is-realized-along.md)

## Proof depends on

- [Compactness theorem for first-order logic](../compactness-theorem-for-first-order-logic.md)
- [Realizing all types over a model](../categoricity-and-stability/saturated-models/exists-elementary-embedding-forall-is-re.md)

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 10 (`syllabus_week_8.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_8.pdf), University of Amsterdam, Spring 2016, §2, Lemma 10.5, p. 2 (with proof via the compactness theorem applied to the union of the elementary diagram of $M$ and all finitely satisfiable $1$-types over subsets of $M$ with fresh constants).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.1, Lemma 4.1.4, p. 19 (same compactness construction realizing all types in $L_M$ over $M$).

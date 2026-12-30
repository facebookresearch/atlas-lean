# Testing a computable number for zero is co-RE-hard

Deciding whether a computable number in the unit interval equals zero is co-RE-hard: every problem whose complement is
recursively enumerable reduces to it.

**Lemma (Demaine and Langerman).** Consider the problem whose inputs are [computable](polygon-tilings-and-computable-polygons.md)
numbers $r \in [0, 1]$, each given by a machine as on that page, and whose yes-instances are those with $r = 0$. This
problem is [co-RE-hard](polygon-tilings-and-computable-polygons.md): for every set $A \subseteq \mathbb{N}$ whose
complement is recursively enumerable, there is a computable map sending each $k \in \mathbb{N}$ to a machine computing a
number $r_k \in [0, 1]$ such that $k \in A$ if and only if $r_k = 0$.

## Remarks

The source's claims beyond the statement above. It states, without proof, that testing a computable number for zero, and
testing two computable numbers for equality, are co-RE-complete (Section 4.1, p. 39:11).

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md), for computable numbers, co-RE-hardness and computable maps

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md), for the complements of the sets $A$
- [Many-one reducibility is transitive](../../../degrees-and-hierarchies/many-one-reducible-trans.md), to compose the reductions
- [Bounded evaluation of partial recursive codes](../../../computability/kleene-s-recursion-theorem/bounded-evaluation-of-partial-recursive-codes.md), for evaluation within a bound
- [Bounded evaluation is primitive recursive](../../../computability/kleene-s-recursion-theorem/bounded-evaluation-is-primitive-recursive.md), so that the digits of the numbers are computable
- [Finite witnesses for partial recursive evaluation](../../../computability/kleene-s-recursion-theorem/finite-witnesses-for-partial-recursive-evaluation.md), so that a number is zero exactly when the evaluation never halts
- [Parametrized s-m-n theorem](../../../computability/exists-computable-code.md), for a computable map to codes of partial recursive functions

## Expansion

A good expansion links a page, from a source that proves it, for a computable translation of codes of partial recursive
functions into the Turing machines of the [definitions page](polygon-tilings-and-computable-polygons.md), each machine
computing the same function as its code.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): the remark before Theorem 4.3 on testing computable numbers for zero, and its argument (Section 4.1, p. 39:11).

# The intervals of distinct blocks are disjoint subintervals of the unit interval

The intervals that arithmetic coding assigns to the blocks lie in $[0, 1)$ and do not overlap.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), and let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$. Then the [interval](interval-of-a-block.md) $I_{x^n}$ of every block $x^n \in \mathcal{X}^n$ is contained in $[0, 1)$, and the intervals $I_{x^n}$ and $I_{y^n}$ of any two distinct blocks $x^n \ne y^n$ are disjoint.

The page assumes that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Remarks

The page adds the assumptions that the alphabet is finite and that its ordering is a strict total order, as on [Cumulative probability of a block](cumulative-probability-of-a-block.md).

## Depends on

- [Interval of a block](interval-of-a-block.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)

## Proof depends on

- [The lexicographic order on a product over a well-founded linear order is linear](lexicographic-order-on-a-product-is-linear.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 13.1, p. 245 (the statement), and Exercise II.13(b), p. 268.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 9.1, p. 102 (the statement).

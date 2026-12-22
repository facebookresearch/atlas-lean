# Largest dyadic subinterval of a block

The largest dyadic subinterval of a block is the longest dyadic interval inside the interval of the block, the leftmost one when two have that length.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), and let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$. Let $x^n \in \mathcal{X}^n$ be a block with $Q_{X^n}(x^n) > 0$, and consider the [dyadic intervals](../../../Analysis/harmonic-analysis/real-variable-methods/dyadic-maximal-function/dyadic-interval.md) $[m 2^{-k}, (m+1) 2^{-k})$, for integers $k$ and $m$, that are contained in the [interval](interval-of-a-block.md) $I_{x^n}$ of $x^n$. The *largest dyadic subinterval* $D_{x^n}$ of $x^n$ is the leftmost of those of greatest length $2^{-k}$: among them, the one with the least $k$, and for that $k$ the one with the least $m$.

The page assumes that $Q_{X^n}(x^n) > 0$, that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Depends on

- [Interval of a block](interval-of-a-block.md)
- [Dyadic interval](../../../Analysis/harmonic-analysis/real-variable-methods/dyadic-maximal-function/dyadic-interval.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 13.1, p. 245 (display (13.1), the left-most choice and the dyadic intervals).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 9.1, p. 102 (the encoding by the largest dyadic interval, and the misprinted definition of dyadic intervals).

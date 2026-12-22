# The arithmetic code is prefix-free

No arithmetic codeword of a block of positive probability is a prefix of the arithmetic codeword of another such block.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$, and let $S = \{x^n \in \mathcal{X}^n : Q_{X^n}(x^n) > 0\}$ be the set of blocks of positive probability. Then the [arithmetic code](arithmetic-code.md) $f$, which sends each block $x^n \in S$ to a binary word $f(x^n)$, is a [prefix-free code](../prefix-codes/is-prefix-free.md) on $S$: for all distinct blocks $x^n, y^n \in S$, the word $f(x^n)$ is not a prefix of the word $f(y^n)$. When $S$ has only one block, the condition is vacuous.

The page assumes that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Depends on

- [Arithmetic code](arithmetic-code.md)
- [Prefix-free code](../prefix-codes/is-prefix-free.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Proof depends on

- [The intervals of distinct blocks are disjoint subintervals of the unit interval](intervals-of-distinct-blocks-are-disjoint.md)
- [Largest dyadic subinterval of a block](largest-dyadic-subinterval.md)
- [Interval of a block](interval-of-a-block.md)
- [Encode-then-decode, lossless case](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/of-bits-be-to-bits-be-of-lt.md)
- [The fixed-width encoding has the stated length](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/length-to-bits-be.md)
- [Binary fraction of a bit list](binary-fraction-of-a-bit-list.md)
- [The binary fraction of a bit list is its big-endian value over a power of two](binary-fraction-as-big-endian-value.md)
- [Extending a bit list keeps its binary fraction in a dyadic interval](binary-fraction-of-an-extension.md)

## Related topics

- [The shallowest dyadic cell in an arithmetic-coding interval needs at most one extra level](../../not-yet-classified/part-02/largest-dyadic-arithmetic-cell.md): the same prefix property for any finite family of disjoint half-open cells in $[0, 1)$ with positive widths summing to one, together with the choice of depth and the expected-length bound.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); locators follow the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 10.3, p. 206 (Definition 10.8, prefix codes), Section 13.1, p. 246 (the statement), and Exercise II.13(c), p. 268.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 6.2, p. 72 (Definition 6.3, prefix codes), and Section 9.1, p. 102 (the statement).

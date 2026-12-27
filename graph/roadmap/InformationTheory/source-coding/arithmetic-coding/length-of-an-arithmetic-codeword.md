# Length of an arithmetic codeword

The arithmetic codeword of a block of probability $q > 0$ has at least $\log_2(1/q)$ and at most $\lceil \log_2(1/q) \rceil + 1$ bits.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), and let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$. Then for every block $x^n \in \mathcal{X}^n$ with $Q_{X^n}(x^n) > 0$, the length $\ell(f(x^n))$ of its [arithmetic codeword](arithmetic-code.md) $f(x^n)$ satisfies

$$
\log_2 \frac{1}{Q_{X^n}(x^n)} \le \ell(f(x^n)) \le \left\lceil \log_2 \frac{1}{Q_{X^n}(x^n)} \right\rceil + 1.
$$

The page assumes that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Depends on

- [Arithmetic code](arithmetic-code.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Change of base with a total real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithms-to-an-arbitrary-base/change-of-base-with-a-total-real-logarithm.md)
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)

## Proof depends on

- [Interval of a block](interval-of-a-block.md)
- [Largest dyadic subinterval of a block](largest-dyadic-subinterval.md)
- [The fixed-width encoding has the stated length](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/length-to-bits-be.md)
- [Containment of half-open intervals](containment-of-half-open-intervals.md)
- [An upper bound on a logarithm as a power inequality](logarithm-upper-bound.md)
- [Real power with a natural exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md)
- [The intervals of distinct blocks are disjoint subintervals of the unit interval](intervals-of-distinct-blocks-are-disjoint.md)
- [Restricting a finite sum to a set containing the support](restricting-a-finite-sum.md)
- [The shallowest dyadic cell in an arithmetic-coding interval needs at most one extra level](../../not-yet-classified/part-02/largest-dyadic-arithmetic-cell.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 13.1, p. 246 (display (13.2)), and Exercise II.13(c), p. 268.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 9.1, p. 102 (the upper bound).

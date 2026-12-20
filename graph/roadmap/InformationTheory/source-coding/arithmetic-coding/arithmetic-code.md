# Arithmetic code

The arithmetic code sends a block of positive probability whose largest dyadic subinterval is $[m 2^{-k}, (m+1) 2^{-k})$ to the $k$-bit big-endian encoding of $m$.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), and let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$. Let $x^n \in \mathcal{X}^n$ be a block with $Q_{X^n}(x^n) > 0$, and write its [largest dyadic subinterval](largest-dyadic-subinterval.md) as $D_{x^n} = [m 2^{-k}, (m+1) 2^{-k})$. Then $k \ge 0$ and $0 \le m < 2^k$, because $D_{x^n} \subseteq I_{x^n} \subseteq [0, 1)$, where $I_{x^n}$ is the [interval](interval-of-a-block.md) of $x^n$, which lies in $[0, 1)$ by [The intervals of distinct blocks are disjoint subintervals of the unit interval](intervals-of-distinct-blocks-are-disjoint.md). The *arithmetic codeword* $f(x^n)$ of $x^n$ is the [$k$-bit big-endian encoding](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/to-bits-be.md) of $m$, with its bits written as $0$ and $1$. The *arithmetic code* is the map $f$ that sends each block of positive probability to its arithmetic codeword.

The page assumes that $Q_{X^n}(x^n) > 0$, that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Remarks

The source's claims beyond the statement above. Polyanskiy and Wu's book, Section 13.1, p. 246 of the copy read, gives two examples of the binary word that encodes a dyadic interval: the word $110$ for $[3/4, 7/8)$ and the word $1100$ for $[3/4, 13/16)$.

## Depends on

- [Largest dyadic subinterval of a block](largest-dyadic-subinterval.md)
- [Interval of a block](interval-of-a-block.md)
- [The intervals of distinct blocks are disjoint subintervals of the unit interval](intervals-of-distinct-blocks-are-disjoint.md)
- [Fixed-width big-endian encoding of a natural number](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/to-bits-be.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 13.1, pp. 245–246 (the binary expansion of a dyadic interval, its examples and the codeword $f(x^n)$).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 9.1, p. 102 (the codeword $f(x^n)$).

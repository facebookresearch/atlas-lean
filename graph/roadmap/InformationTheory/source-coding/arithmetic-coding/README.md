# Arithmetic coding

Arithmetic coding of the blocks of a fixed length $n$ over a finite ordered alphabet. The blocks are ordered lexicographically, each block receives the subinterval of $[0, 1)$ that starts at the total probability of the blocks before it and whose length is its own probability, and the codeword of a block of positive probability is the $k$-bit binary expansion of the left endpoint of the largest dyadic interval $[m 2^{-k}, (m+1) 2^{-k})$ inside that subinterval.

- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [The lexicographic order on a product over a well-founded linear order is linear](lexicographic-order-on-a-product-is-linear.md)
- [Cumulative probability of a block](cumulative-probability-of-a-block.md)
- [Interval of a block](interval-of-a-block.md)
- [The intervals of distinct blocks are disjoint subintervals of the unit interval](intervals-of-distinct-blocks-are-disjoint.md)
- [Largest dyadic subinterval of a block](largest-dyadic-subinterval.md)
- [Arithmetic code](arithmetic-code.md)
- [Binary fraction of a bit list](binary-fraction-of-a-bit-list.md)
- [The binary fraction of a bit list is its big-endian value over a power of two](binary-fraction-as-big-endian-value.md)
- [Extending a bit list keeps its binary fraction in a dyadic interval](binary-fraction-of-an-extension.md)
- [The arithmetic code is prefix-free](prefix-freeness-of-the-arithmetic-code.md)
- [Containment of half-open intervals](containment-of-half-open-intervals.md)
- [An upper bound on a logarithm as a power inequality](logarithm-upper-bound.md)
- [Restricting a finite sum to a set containing the support](restricting-a-finite-sum.md)
- [Length of an arithmetic codeword](length-of-an-arithmetic-codeword.md)

## Sources

Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351), Section 13.1 and Exercise II.13; read in the [authors' prepublication copy](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), pp. 245–246 and 268.

Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, [MIT OpenCourseWare](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf), Section 9.1, p. 102.

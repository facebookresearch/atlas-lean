# The arithmetic code is prefix-free

No arithmetic codeword of a block of positive probability is a prefix of the arithmetic codeword of another such block.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$, and let $S = \{x^n \in \mathcal{X}^n : Q_{X^n}(x^n) > 0\}$ be the set of blocks of positive probability. Then the [arithmetic code](arithmetic-code.md) $f$, which sends each block $x^n \in S$ to a binary word $f(x^n)$, is a [prefix-free code](../prefix-codes/is-prefix-free.md) on $S$: for all distinct blocks $x^n, y^n \in S$, the word $f(x^n)$ is not a prefix of the word $f(y^n)$.

The page assumes that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Depends on

- [Arithmetic code](arithmetic-code.md)
- [Prefix-free code](../prefix-codes/is-prefix-free.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)

## Proof depends on

- [The intervals of distinct blocks are disjoint subintervals of the unit interval](intervals-of-distinct-blocks-are-disjoint.md)
- [Encode-then-decode, lossless case](../../../ComputerScience/algebraic-and-numerical-algorithms/bit-and-combinatorial-primitives/fixed-width-binary-encodings/of-bits-be-to-bits-be-of-lt.md)
- [The fixed-width encoding has the stated length](../../../ComputerScience/algebraic-and-numerical-algorithms/bit-and-combinatorial-primitives/fixed-width-binary-encodings/length-to-bits-be.md)

## Expansion

Both sources leave the proof as an exercise. Besides the pages under `## Proof depends on`, it needs two steps, where $0.v = \sum_{i} v_i 2^{-i}$ is the binary fraction with the digits of a binary word $v = v_1 \cdots v_{|v|}$. The first: if a binary word $u = u_1 \cdots u_j$ is a prefix of a binary word $w$, then $0.u \le 0.w < 0.u + 2^{-j}$. The declaration `MathlibExt.InformationTheory.ArithmeticCoding.fracVal_mem_dyadic_of_isPrefix` proves that step, for bit lists and their binary fractions in $\mathbb{Q}$. The second: $0.v = N(v) / 2^{|v|}$ for every binary word $v$, where $N(v)$ is the [big-endian decoding](../../../ComputerScience/algebraic-and-numerical-algorithms/bit-and-combinatorial-primitives/fixed-width-binary-encodings/of-bits-be.md) of $v$; with the pages under `## Proof depends on`, it gives $0.f(x^n) = m 2^{-k}$ when $D_{x^n} = [m 2^{-k}, (m+1) 2^{-k})$. The declaration `MathlibExt.InformationTheory.ArithmeticCoding.fracVal_eq_ofBitsBE` proves that step, for bit lists and their binary fractions in $\mathbb{Q}$. A good expansion lists pages that state the two steps, such as those declarations' pages, under `## Proof depends on`. A lead for the first step in the sources: the proofs of the Kraft–McMillan theorem in the book (Theorem 10.9, p. 208 of the copy read) and in the lecture notes (Theorem 6.5, p. 73) use that two numbers whose binary expansions agree in their first $l_i$ bits differ by at most $2^{-l_i}$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 10.3, pp. 206 and 208 (Definition 10.8 and the proof of Theorem 10.9), Section 13.1, p. 246 (the statement), and Exercise II.13(c), p. 268.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 6.2, pp. 72–73 (Definition 6.3, Remark 6.3 and the proof of Theorem 6.5), and Section 9.1, p. 102 (the statement).

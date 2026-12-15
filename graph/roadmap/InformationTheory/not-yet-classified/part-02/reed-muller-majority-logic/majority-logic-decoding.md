# Majority-logic decoding up to half the binary Reed–Muller distance

Let $0\le r\lt m$,
$n=2^m$ and $d=2^{m-r}$. The binary Reed–Muller code of order $r$ has minimum distance $d$.
From a received evaluation table with fewer than $d/2$ erroneous entries, the decoder recovers
all coefficients of the transmitted squarefree polynomial. It has a uniform $O(n^2)$-time
implementation: one unit-cost random-access program, with a constant independent of $m,r$ and
the received table, halts within this bound and returns the majority-logic coefficients.
Input consists of $m,r$ and the received bits; input points and output monomials are ordered by
binary mask, with coordinate zero the least significant bit. Ties in the majority vote are set
to zero; correctness inside the stated radius does not require a tie rule.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §13.2.2, Theorem 13.2.6, p. 280, and Algorithm 13.2.1 with Lemma 13.2.5, pp. 279–280; the uniform random-access-machine formulation of the time bound is this statement's.

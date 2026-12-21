# Zyablov bound for explicit linear codes

Fix a prime power $q$, a relative distance $0<\delta<1-1/q$, and slack $0<\varepsilon<1-1/q-\delta$. Let $H_q$ be the base-$q$ entropy, with inverse taken on its increasing branch. For each inner rate parameter $0<r<1-H_q(\delta+\varepsilon)$, every target rate

$$
0<R<r\left(1-\frac{\delta}{H_q^{-1}(1-r)-\varepsilon}\right)
$$

is reached or exceeded by $q$-ary linear codes at an unbounded sequence of block lengths, with relative distance at least $\delta$. Their generator matrices are constructible in time polynomial in the block length for fixed parameters. The strict bound on $R$ gives the rate tradeoff without asserting that a maximizing $r$ is attained or that every block length is used.

## Depends on

- [Linear code](../linear-codes/linear-code.md)
- [Minimum distance](../linear-codes/min-dist.md)
- [Increasing inverse of the q-ary entropy](q-ary-entropy-inverse.md)

## Proof depends on

- [Parameters of concatenated linear codes](../../not-yet-classified/part-02/concatenated-code/concatenate-parameters.md)
- [Reed–Solomon code](../polynomial-codes-and-finite-field-roots/reed-solomon-codes/code.md)
- [Reed–Solomon codes meet the Singleton bound](../polynomial-codes-and-finite-field-roots/reed-solomon-codes/min-dist-code-eq-singleton.md)
- [Gilbert–Varshamov bound for linear codes](../hamming-space-bounds/bounds-on-code-size/exists-linear-code-finrank-eq.md)
- A singly exponential construction of an inner linear code at the Gilbert–Varshamov bound.

## Proof outline

Fix $r$ and use an inner code with relative distance at least $H_q^{-1}(1-r)-\varepsilon$. Give the outer Reed–Solomon code enough redundancy that the product of the two relative distances is at least $\delta$. The product of the rates can then approach the displayed bound from below. Over an extension field of size $q^k$, the outer length can be $q^k-1$ and the inner block length is of order $k$ for fixed $r$. The singly exponential inner construction is therefore polynomial in the concatenated block length. This is a bound for constructing the generator matrix, not for querying its entries in polylogarithmic time.

## Expansion

Link the constructive inner-code step separately from the existence bound: the remaining prerequisite is a linear Gilbert–Varshamov construction with work singly exponential in the inner block length. Enumerating all generator matrices gives a larger running-time bound and does not justify the polynomial generator-matrix construction above.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), August 26, 2025, Section 10.2 and Theorem 10.2.1, pp. 190–192; the construction refers to Exercise 4.6 for the inner code.

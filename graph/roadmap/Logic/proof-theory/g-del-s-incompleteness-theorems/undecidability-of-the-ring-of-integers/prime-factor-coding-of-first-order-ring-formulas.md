# Prime-factor coding of first-order ring formulas

**Definition (Koenigsmann, Section 1.2, p. 7).** The alphabet of first-order ring arithmetic consists of the twelve distinct symbols $+$, $\cdot$, $0$, $1$, $=$, `(`, `)`, $\neg$, $\to$, $\forall$, $v$, and `'`. For each nonnegative integer $n$, write the variable $v_n$ as $v$ followed by $n$ copies of the prime mark `'`. Fix an injective assignment $c$ that gives each alphabet symbol $a$ a positive integer $c(a)$.

Let $p_1 < p_2 < \cdots$ be the primes in increasing order, with $p_1 = 2$. For any nonempty finite string $a_1\cdots a_k$ ($k \ge 1$) over this alphabet, including any first-order ring formula written over it, define its code relative to $c$ by

$$
p_1^{c(a_1)}\cdots p_k^{c(a_k)}.
$$

Unique prime factorization recovers the exponents in order of increasing primes, and the fixed assignment $c$ identifies the unique symbol for each exponent.

For example, with symbol codes $2,4,1,3$ for $\neg,0,=,1$ respectively, the string consisting of these four symbols in that order has code $2^2\cdot 3^4\cdot 5^1\cdot 7^3=555660$ (Section 1.2, p. 7).

## Sources

- Jochen Koenigsmann, “Undecidability in Number Theory,” in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5>; read as [arXiv:1309.0441v1](https://arxiv.org/abs/1309.0441v1), Section 1.2, p. 7 (alphabet, coding, and worked example).

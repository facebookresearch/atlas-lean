# Polynomial-time generation of exactly unitary approximants of the Hadamard and phase gates

A *target* is the Hadamard gate $H$ or a controlled phase $\operatorname{diag}(1, 1, 1, e^{2 \pi i / 2^k})$ with an integer $k \ge 0$. There is an algorithm that, given a target and a rational accuracy $0 < \varepsilon \le 1$, computes a matrix $M$ with entries in $\mathbb Q(i)$, of size $2 \times 2$ for $H$ and $4 \times 4$ for a controlled phase, such that

1. $M$ is exactly unitary, and its distance from the target in the operator norm is at most $\varepsilon$;
2. the numerators and denominators of the entries of $M$ have $O(\log(2 / \varepsilon))$ bits;
3. the running time is polynomial in the length of the input, where $k$ and the numerator and the denominator of $\varepsilon$ are given in binary.

For a controlled phase with $k \le 2$ the matrix $M$ is equal to the target. In all other cases the algorithm also returns a certificate for item 1: either the inequality $2^{k} \varepsilon \ge 7$, in which case $M$ is the identity matrix, or rational numbers $a_j \le \tan(\pi / 2^j) \le b_j$ with the [conditions that prove these bounds](rational-enclosures-of-half-angle-tangents.md) and with $b_j - a_j \le \varepsilon / 2$ for the last index $j$, from which $M$ is [computed exactly](exactly-unitary-gates-from-a-rational-half-angle-tangent.md).

## Depends on

- [Rational enclosures of tan(π/2^j) by the half-angle recursion](rational-enclosures-of-half-angle-tangents.md)
- [Exactly unitary gates from a rational half-angle tangent](exactly-unitary-gates-from-a-rational-half-angle-tangent.md)
- [Polynomial-time computable functions](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [The Hadamard matrix](hadamard.md)

## Proof depends on

- [Rational enclosures of tan(π/2^j) by the half-angle recursion](rational-enclosures-of-half-angle-tangents.md): the enclosures have the width that is asked for and are computed in polynomial time
- [Exactly unitary gates from a rational half-angle tangent](exactly-unitary-gates-from-a-rational-half-angle-tangent.md): unitarity and the bound for the error

## Expansion

A good expansion treats separately the phases that are so close to $1$ that the identity matrix is accurate enough, which keeps the number of steps polynomial in the length of $k$, and it says how $k$, $\varepsilon$ and the output are encoded.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, <https://arxiv.org/abs/1907.09415v6>, Section 2.2 (not read; unverified), for the use of approximants of gates, as background only.

The construction is derived here.

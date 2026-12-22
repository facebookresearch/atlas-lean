# Radical ideals correspond to algebraic subsets

Let $k$ be an algebraically closed field, $n$ a natural number and $A = k[X_1, \dots, X_n]$. For a set $S \subseteq A$ of polynomials let

$$
V(S) = \lbrace (a_1, \dots, a_n) \in k^n : f(a_1, \dots, a_n) = 0 \text{ for all } f \in S \rbrace
$$

be its zero set; the subsets of $k^n$ of this form are the *algebraic subsets* of $k^n$. For a subset $W \subseteq k^n$ let $I(W) = \lbrace f \in A : f(P) = 0 \text{ for all } P \in W \rbrace$, an ideal of $A$. An ideal $\mathfrak a$ of $A$ is *radical* if it equals its radical $\sqrt{\mathfrak a}$.

Then $\mathfrak a \mapsto V(\mathfrak a)$ is a bijection from the set of radical ideals of $A$ onto the set of algebraic subsets of $k^n$, and its inverse is $W \mapsto I(W)$.

## Depends on

- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Radical of an ideal](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

- [Hilbert's Nullstellensatz](hilbert-nullstellensatz.md)

## Remarks

- Milne's proof combines the strong Nullstellensatz, $I(V(\mathfrak a)) = \sqrt{\mathfrak a}$ for every ideal $\mathfrak a$ (his Theorem 2.16, the case $K = k$ of the linked page), with his Proposition 2.14, which says that $V(I(W))$ is the smallest algebraic subset of $k^n$ containing $W$.

## Sources

- J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>: Corollary 2.17, p. 42, with its proof; algebraic subsets, Section 2a, p. 36; the ideal $I(W)$, Section 2e, p. 40; Proposition 2.14 and radical ideals, p. 41; Theorem 2.16 (Strong Nullstellensatz), p. 42; the standing convention that $k$ is algebraically closed is in the Notation section, p. 6.

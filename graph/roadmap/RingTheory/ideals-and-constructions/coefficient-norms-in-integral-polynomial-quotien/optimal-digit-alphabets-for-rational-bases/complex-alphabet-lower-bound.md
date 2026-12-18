# Lower bound for finite complex alphabets in a rational base

Let $a,b\in\mathbb Z$ satisfy $a>|b|\ge 1$ and have no common positive divisor other than $1$, and put $\alpha=a/b$. Let $R=\{P(\alpha):P\in\mathbb Z[X]\}$, viewed as a subset of $\mathbb C$. Suppose a finite set $S\subseteq\mathbb C$ represents every element of $R$ and no other elements by sums $\sum_{i=0}^{n}d_i\alpha^i$, where $n$ ranges over nonnegative integers and every $d_i$ belongs to $S$. Then

$$
|S|\ge\begin{cases}
a,&a\ne b+1,\\
2a-1,&a=b+1.
\end{cases}
$$

There is no assumption that $S$ consists of integers or contains zero.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)

## Proof depends on

- [Residues modulo an expanding rational base](rational-base-residue-quotient.md)

## Sources

- Shigeki Akiyama, Jörg M. Thuswaldner and Toufik Zaïmi, Comments on the height reducing property II, Indagationes Mathematicae (N.S.) 26 (2015), 28–39, doi:10.1016/j.indag.2014.07.002; arXiv:1403.7480v1, Section 1, Theorem 2(v), p. 3, and Section 3, proofs of Theorem 1, p. 6, and Theorem 2(v), pp. 10–11.

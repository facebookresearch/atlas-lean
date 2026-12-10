# The Euclidean algorithm for a pair of elements

Let $R$ be a Euclidean domain with decidable equality and chosen remainder operation
$r(b,a)$ for division of $b$ by $a$. The Euclidean algorithm selects a greatest common
divisor by the recursion

$$
G(a,b)=
\begin{cases}
b,&a=0,\\
G(r(b,a),a),&a\ne0.
\end{cases}
$$

The first argument decreases in the well-founded remainder relation in the recursive
case. The stopping value is the element returned, with no further normalization by a unit;
in particular $G(0,0)=0$.

## Sources

- Keith Conrad, [*Remarks about Euclidean Domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), PDF of March 3, 2024, §1, pp. 1–2 (classical Euclidean algorithm).
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 4.3, p. 7 (the Gaussian-integer case).
- Pinned formal statement: [EuclideanDomain.gcd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L180 "EuclideanDomain.gcd").

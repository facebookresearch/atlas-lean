# Root scaling preserves and reflects monicity

Let $R$ be a unital semiring, not necessarily commutative, $p\in R[X]$ and $s\in R$. Write $S_s(p)$ for the [polynomial obtained by scaling the roots by $s$](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/coefficient-transformation.md). Then $S_s(p)$ is monic if and only if $p$ is monic, even for $s=0$.

Here monic means that the leading coefficient is $1$. The zero polynomial has leading coefficient $0$, so it is monic precisely when $0=1$ in $R$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.monic_scaleRoots_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L91 "Polynomial.monic_scaleRoots_iff").

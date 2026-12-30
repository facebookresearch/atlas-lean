# Minimal covers and associated coordinate primes of a square-free monomial ideal

Let $k$ be a field and $R=k[x_0,\ldots,x_n]$. Let $I$ be a nonzero proper ideal with a set of square-free monomial generators. Write $\mathcal H$ for the family of their supports, the sets of indices of the variables appearing in each generator. A cover is a subset of $\{0,\ldots,n\}$ meeting every member of $\mathcal H$. Let $\mathcal E$ be the family of inclusion-minimal covers and put $P_E=(x_i:i\in E)$.

Then $\mathcal E$ is nonempty and finite, and

$$
I=\bigcap_{E\in\mathcal E}P_E,\qquad
\operatorname{Ass}_R(R/I)=\{P_E:E\in\mathcal E\},\qquad
\operatorname{ht}(P_E)=|E|\quad(E\in\mathcal E).
$$

Here the associated primes are the prime annihilators of nonzero classes in $R/I$.

## Depends on

- [Monomial ideals in a polynomial ring](../monomial-ideal.md) gives the generator convention; square-freeness is required of the generators, not of every monomial in $I$.
- [A finitely generated module over a Noetherian ring has only finitely many associated primes](../../../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-finite.md) gives the associated-prime convention for $R/I$. For the chain definition see [Height of a prime ideal](../../../../local-rings/krull-dimension/height-of-prime-ideal.md).
- [Primality of a coordinate ideal](../coordinate-primes.md)

## Proof depends on

- [Membership in a monomial ideal](../membership.md)
- [The support test for coordinate ideals](../coordinate-membership.md)
- [Hilbert basis theorem](../../../../noetherian-and-artinian-rings/hilbert-basis-theorem.md), iterated from the field through the finitely many variables.
- [Krull's height theorem for commutative Noetherian rings](../../../../local-rings/krull-height-theorem.md) gives the upper bound.
- A prime containing a finite product of ideals contains one of the factors.

## Expansion

Check the associated-prime convention in the source. Use the complement of a monomial support to detect failure of membership. For each minimal cover exhibit a class with precisely that prime as annihilator.

## Sources

- Susan M. Cooper, Robert J. D. Embree, Huy Tài Hà and Andrew H. Hoefel, *Symbolic powers of monomial ideals*, DOI 10.1017/S0013091516000110, for the containment problem.

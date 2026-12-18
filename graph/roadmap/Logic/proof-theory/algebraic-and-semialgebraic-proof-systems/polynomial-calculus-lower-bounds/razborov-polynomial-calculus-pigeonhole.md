# Razborov: polynomial calculus lower bound for the pigeonhole principle

Razborov proved that the pigeonhole principle with more pigeons than holes requires polynomial calculus refutations of degree greater than half the number of holes, over every field.

**Theorem (Razborov, 1998).** Let $F$ be any field and $m > n \ge 1$ integers. Let $\mathrm{PHP}^m_n$ be the following system of polynomials in the variables $x_{ij}$ ($i \in [m]$, $j \in [n]$): the pigeon axioms $1 - \sum_{j=1}^{n} x_{ij}$ for $i \in [m]$, the hole axioms $x_{ij} x_{i'j}$ for $i \ne i'$ and $j \in [n]$, and the Boolean axioms $x_{ij}^2 - x_{ij}$. The system has no common $\{0,1\}$-solution: a pigeon axiom forces every pigeon into at least one hole (a $0/1$ sum equal to $1$ in $F$ is nonzero), while the hole axioms allow at most one pigeon per hole. Then $\mathrm{PHP}^m_n$ has no polynomial calculus refutation over $F$ all of whose lines have degree at most $n/2$; equivalently, every refutation has degree at least $\lfloor n/2 \rfloor + 1$.

## Expansion

For $d \le n/2$, Razborov constructs a linear operator $R$ on the space of multilinear polynomials of degree at most $d$ (a pseudo-ideal operator) such that $R$ vanishes on all axioms multiplied by monomials within degree $d$, $R$ commutes with multiplication by a variable whenever the degree stays at most $d$, and $R(1) = 1$. Every polynomial derived in a degree-$d$ refutation then lies in the kernel of $R$, so $1$ cannot be derived. The operator reduces monomials modulo the axioms using partial matchings of pigeons to holes, and the key lemma, proved through a basis of pigeon-dance polynomials, shows that the reduction is well defined up to degree $n/2$.

Key unstated prerequisites needed before this node is ready for formalization:

- Polynomial calculus refutations and their degree.
- Pseudo-ideal operators as degree lower-bound witnesses.
- Combinatorics of partial matchings between pigeons and holes underlying the reduction operator.

## Depends on

- [Polynomial calculus](../polynomial-calculus.md)

## Proof depends on

- [Polynomial calculus](../polynomial-calculus.md)

## Sources

- A. A. Razborov, "Lower bounds for the polynomial calculus", Computational Complexity 7(4) (1998), 291–324, [doi:10.1007/s000370050013](https://doi.org/10.1007/s000370050013) (main theorem on the pigeonhole principle).

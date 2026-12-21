# Reduction from padded halting to explicit entangled 3SAT

There exist $s\in(0,1)$ and a polynomially bounded function $p:\mathbb N\to\mathbb N$ with $2^{p(n)}\ge n$ for every $n$ such that there is a [polynomial-time reduction](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/promise-reduces.md) from the $f$-[padded halting problem](padded-halting-problem.md) with $f(n)=2^{p(n)}$ to [$\mathrm{CSP}_{c\text{-}v}(\mathrm{3SAT})^{\ast}_{1,s}$](constraint-system-games-and-entangled-csps.md).

## Depends on

- [Polynomial-time reduction between promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/promise-reduces.md)
- [The padded halting problem](padded-halting-problem.md)
- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)

## Proof depends on

None.

## Expansion

- Prove that there exists a constant $0<s<1$ such that there is a polynomial-time reduction from the halting problem to $\mathrm{SuccinctCSP}_{c\text{-}v}(\mathrm{3SAT})_{1,s}^\ast$ (used without proof in Culf, Mastel, Paddock and Spirig, 2026, Theorem 16, citing E. Culf and K. Mastel, *RE-completeness of entangled constraint satisfaction problems*, 2024).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Lemma 18 (pp. 71:16–71:17).

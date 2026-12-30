# Reduction from padded halting to explicit entangled 3SAT

There exist $s\in(0,1)$ and a polynomially bounded function $p:\mathbb N\to\mathbb N$ with $2^{p(n)}\ge n$ for every $n$ such that there is a [polynomial-time reduction](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/promise-reduces.md) from the $f$-[padded halting problem](padded-halting-problem.md) with $f(n)=2^{p(n)}$ to [$\mathrm{CSP}_{c\text{-}v}(\mathrm{3SAT})^{\ast}_{1,s}$](constraint-system-games-and-entangled-csps.md).

## Depends on

- [Polynomial-time reduction between promise problems](../../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/promise-reduces.md)
- [The padded halting problem](padded-halting-problem.md)
- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)

## Proof depends on

- [3-clause](../../../../Combinatorics/probabilistic-combinatorics/random-3-sat-threshold/clause.md)
- [Satisfaction of a 3-clause](../../../../Combinatorics/probabilistic-combinatorics/random-3-sat-threshold/clause-sat.md)
- [Polymorphisms of a finite structure and its polymorphism clone Pol(A)](../../../../TheoryOfComputation/np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/polymorphism-clone-of-a-finite-structure.md)
- [Weak near-unanimity, Taylor, Siggers and cyclic operations on a finite set](../../../../TheoryOfComputation/np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/wnu-taylor-siggers-cyclic-operations.md)
- [Entangled constraint satisfaction problems without a weak near-unanimity polymorphism are RE-complete in the non-TVF, Boolean and 3-coloring cases](entangled-csps-with-np-complete-constraints-are.md)

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Lemma 18 (pp. 71:16–71:17).

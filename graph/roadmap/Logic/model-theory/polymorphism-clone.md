# The polymorphism clone of a relational structure

Let $\mathcal A$ be a relational structure with nonempty domain $A$ and relation symbols of finite arity. For an integer $n\ge 1$, a function $f:A^n\to A$ is an $n$-ary polymorphism of $\mathcal A$ if, for every $k$-ary relation $R$ of $\mathcal A$ and every choice of $n$ tuples in $R$, applying $f$ to the $n$ entries in each coordinate $j$, for $1\le j\le k$, produces a tuple that also belongs to $R$. The family of these operations over all positive arities is denoted by $\mathrm{Pol}(\mathcal A)$ and is called the polymorphism clone of $\mathcal A$.

## Depends on

- [Operation](../../TheoryOfComputation/np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/operation.md)

## Proof depends on

None.

## Sources

- M. Pinsker, J. Rydval, M. Schöbi, C. Spiess, and P. Winkler, "Three Fundamental Questions in Infinite-Domain Constraint Satisfaction", arXiv:2502.06621v4 (2026), Section 1.1, p. 2. Conference version: M. Pinsker, J. Rydval, M. Schöbi, and C. Spiess, "Three Fundamental Questions in Modern Infinite-Domain Constraint Satisfaction", MFCS 2025, doi:10.4230/LIPIcs.MFCS.2025.83.

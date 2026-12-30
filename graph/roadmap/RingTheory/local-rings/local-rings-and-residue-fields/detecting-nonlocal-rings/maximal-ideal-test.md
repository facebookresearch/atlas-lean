# Detecting nonlocality by distinct maximal ideals

Let $R$ be a commutative semiring with identity and $0\ne 1$. The following are equivalent:

1. $R$ is not local.
2. The maximal spectrum of $R$ has at least two points.
3. There exist distinct maximal ideals $\mathfrak m_1,\mathfrak m_2$ of $R$.

A point of the maximal spectrum is a maximal proper ideal. Locality here means that in every expression $a+b=1$ in $R$, at least one summand is a unit. The assertion requires neither subtraction nor finitely many maximal ideals.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (3.5), p. 11, defines a local **commutative ring** by the uniqueness of its maximal ideal. The three-way equivalence for a nontrivial commutative semiring is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalRing.not_isLocalRing_tfae](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/NonLocalRing.lean#L67 "IsLocalRing.not_isLocalRing_tfae").

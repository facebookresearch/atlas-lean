# Equivalent conditions for a Noetherian local domain to be a DVR

Let $A$ be a Noetherian local integral domain that is not a field. Write $\mathfrak m$ for
its maximal ideal and $k=A/\mathfrak m$ for its residue field. The following conditions are
equivalent:

1. $A$ is a discrete valuation ring.
2. $A$ is a valuation ring.
3. $A$ is a Dedekind domain.
4. $A$ is integrally closed in its fraction field and has exactly one nonzero prime ideal.
5. The maximal ideal $\mathfrak m$ is principal.
6. The $k$-vector space $\mathfrak m/\mathfrak m^2$ has dimension one.
7. For each nonzero ideal $I$ of $A$, there is a nonnegative integer $n$ with $I=\mathfrak m^n$.

## Sources

- Dan Abramovich, [*Discrete valuation rings and Dedekind domains*](https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch9.pdf), MA 252, March 11, 2017, slide 5, theorem, with proof on slides 6–7.

Under the dimension-one hypothesis, slide 5 gives conditions 1, 5, 6 and 7, and condition 4 in the form that $A$ is integrally closed. The pinned Mathlib theorem assumes instead that $A$ is not a field, includes uniqueness of the nonzero prime in condition 4, and supplies the valuation-ring and Dedekind-domain conditions (2 and 3).

- Pinned formal statement: [IsDiscreteValuationRing.TFAE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean#L208 "IsDiscreteValuationRing.TFAE").

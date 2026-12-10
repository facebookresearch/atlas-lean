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

## Remarks

The source's claims beyond the statement above. For the dimension-one formulation, Abramovich (slide 5, condition (vi)) lists one more equivalent condition: “there is $x$ such that every nonzero ideal is $(x^k)$.”

## Sources

- Dan Abramovich, [*Discrete valuation rings and Dedekind domains*](https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch9.pdf), MA 252, March 11, 2017, slide 5, theorem, with proof on slides 6–7.

Abramovich takes a Noetherian local domain of dimension one. The formal equivalence instead assumes that the domain is not a field; its integral-closedness condition includes uniqueness of the nonzero prime.

- Pinned formal statement: [IsDiscreteValuationRing.TFAE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean#L208 "IsDiscreteValuationRing.TFAE").

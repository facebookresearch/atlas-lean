# At a maximal ideal the quotient maps bijectively onto the residue field

Let $\mathfrak m$ be a maximal ideal of a commutative ring $R$ with identity. The natural map

$$R/\mathfrak m\longrightarrow R_{\mathfrak m}/\mathfrak mR_{\mathfrak m},\qquad [a]\longmapsto [a/1],$$

is bijective. Thus every element on the right is the image of exactly one **class** modulo $\mathfrak m$, not necessarily of a unique element of $R$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Corollary (2.17), p. 9, for the field quotient by a maximal ideal, and Corollary (12.23), p. 75, for the fraction-field description at a prime. The formulation in terms of bijectivity of this map is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.bijective_algebraMap_quotient_residueField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L134 "Ideal.bijective_algebraMap_quotient_residueField").

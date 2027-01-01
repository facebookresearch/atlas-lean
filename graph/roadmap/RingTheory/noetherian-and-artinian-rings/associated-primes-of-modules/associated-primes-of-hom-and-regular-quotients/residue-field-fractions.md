# The residue field at a prime as a field of fractions

Let $R$ be a commutative ring with identity and $\mathfrak p$ a prime ideal. Write $R_{\mathfrak p}$ for the localization at $R\setminus\mathfrak p$ and $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ for its residue field.

The map $R/\mathfrak p\to\kappa(\mathfrak p)$ sending the class of $r$ to the residue of $r/1$ makes $\kappa(\mathfrak p)$ a field of fractions of $R/\mathfrak p$. In other words, it realizes the localization of the quotient domain at all its nonzero elements.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (11.23.1), p. 70, and Corollary (12.23) with its proof, p. 75.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.ResidueField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L24-L33), [Localization.AtPrime.map_eq_maximalIdeal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/AtPrime/Basic.lean#L204-L208), [Ideal.algebraMap_quotient_residueField_mk and instIsFractionRingQuotientIdealResidueField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L95-L125), and [IsFractionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean#L51-L53).

# The canonical map to the residue field has kernel the prime ideal

Let $R$ be a commutative ring with identity and $\mathfrak p$ a prime ideal. Write $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ for the residue field at that prime. Let $\rho:R\to\kappa(\mathfrak p)$ be the composite of localization at $\mathfrak p$ and reduction modulo the maximal ideal of $R_{\mathfrak p}$. Then $\ker(\rho)=\mathfrak p$. The ideal is taken in $R$, not in its localization.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, §(1.6), pp. 3–4, for the kernel of a quotient map, and Corollary (12.23), p. 75, for the fraction-field description of the residue field at a prime. The displayed kernel is that of the composite in the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.ker_algebraMap_residueField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L80 "Ideal.ker_algebraMap_residueField").

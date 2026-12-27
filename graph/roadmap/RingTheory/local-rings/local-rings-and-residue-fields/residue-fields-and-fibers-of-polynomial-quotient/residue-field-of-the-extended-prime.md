# The residue field at an extended polynomial prime

Let $R$ be a commutative ring with identity and let $\mathfrak p\subset R$ and $\mathfrak q\subset R[X]$ be prime ideals. Assume that $\mathfrak q$ contracts to $\mathfrak p$ under the inclusion of constants and that $\mathfrak q=\mathfrak pR[X]$. Use the $R_{\mathfrak p}$-algebra structure on $R[X]_{\mathfrak q}$ compatible with the maps from $R$. Write $k=\kappa(\mathfrak p)$ and $l=\kappa(\mathfrak q)$ for the residue fields of these local rings.

There is a canonical $k$-algebra isomorphism

$$\theta:l\;\xrightarrow{\ \sim\ }\;k(T),$$

where $T$ is an indeterminate and $k(T)$ is the fraction field of $k[T]$. The prime used here is the whole extension of the coefficient ideal: knowing the contraction alone is not the stated hypothesis.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (12.23), p. 75, for the description of a prime residue field as the fraction field of the quotient by that prime. The polynomial-specific isomorphism is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.residueFieldMapCAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Polynomial.lean#L34 "Polynomial.residueFieldMapCAlgEquiv").

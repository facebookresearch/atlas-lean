# The rational function variable under the inverse isomorphism

Let $R$ be a commutative ring with identity and let $\mathfrak p\subset R$ and $\mathfrak q\subset R[X]$ be prime ideals. Assume that $\mathfrak q$ contracts to $\mathfrak p$ under the inclusion of constants and that $\mathfrak q=\mathfrak pR[X]$. Use the $R_{\mathfrak p}$-algebra structure on $R[X]_{\mathfrak q}$ compatible with the maps from $R$. Write $k=\kappa(\mathfrak p)$ and $l=\kappa(\mathfrak q)$ for the residue fields of these local rings. Let $\theta:l\xrightarrow{\sim} k(T)$ be the canonical isomorphism for the extended prime. Then

$$\theta^{-1}(T)=[X]_{\mathfrak q},$$

where the right-hand side is the image of the polynomial variable under $R[X]\to l$. Thus the formal variable of the rational function field goes back to the class of the original polynomial variable.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.residueFieldMapCAlgEquiv_symm_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Polynomial.lean#L95 "Polynomial.residueFieldMapCAlgEquiv_symm_X").

# Constants under the inverse residue-field isomorphism

Let $R$ be a commutative ring with identity and let $\mathfrak p\subset R$ and $\mathfrak q\subset R[X]$ be prime ideals. Assume that $\mathfrak q$ contracts to $\mathfrak p$ under the inclusion of constants and that $\mathfrak q=\mathfrak pR[X]$. Use the $R_{\mathfrak p}$-algebra structure on $R[X]_{\mathfrak q}$ compatible with the maps from $R$. Write $k=\kappa(\mathfrak p)$ and $l=\kappa(\mathfrak q)$ for the residue fields of these local rings. Let $\theta:l\xrightarrow{\sim} k(T)$ be the isomorphism for the extended prime and let $\iota:k\to l$ be the induced coefficient-field map. For every $a\in k$, if $C(a)$ is the constant rational function with value $a$, then

$$\theta^{-1}(C(a))=\iota(a).$$

The input may be any element of the residue field $k$, not only the image of an element of $R$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.residueFieldMapCAlgEquiv_symm_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Polynomial.lean#L90 "Polynomial.residueFieldMapCAlgEquiv_symm_C").

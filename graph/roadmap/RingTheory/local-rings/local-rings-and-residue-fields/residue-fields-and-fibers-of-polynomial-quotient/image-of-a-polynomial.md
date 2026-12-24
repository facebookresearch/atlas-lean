# The residue-field isomorphism on an arbitrary polynomial

Let $R$ be a commutative ring with identity and let $\mathfrak p\subset R$ and $\mathfrak q\subset R[X]$ be prime ideals. Assume that $\mathfrak q$ contracts to $\mathfrak p$ under the inclusion of constants and that $\mathfrak q=\mathfrak pR[X]$. Use the $R_{\mathfrak p}$-algebra structure on $R[X]_{\mathfrak q}$ compatible with the maps from $R$. Write $k=\kappa(\mathfrak p)$ and $l=\kappa(\mathfrak q)$ for the residue fields of these local rings. Write $\theta:l\to k(T)$ for the canonical isomorphism at the extended prime. For $h=\sum_j a_jX^j\in R[X]$, let $[h]_{\mathfrak q}$ denote its image in $l$, and let $\bar a_j$ be the image of $a_j$ in $k$. Then

$$\theta([h]_{\mathfrak q})=\sum_j\bar a_j T^j\quad\text{in }k(T).$$

The right-hand side is the polynomial with mapped coefficients included in the rational function field, not its value at a chosen element of $k$.

## Sources

- A. Gathmann, [*Algebraic Geometry*](https://agag-gathmann.math.rptu.de/class/alggeom-2002/alggeom-2002.pdf), Kaiserslautern course notes, 2002/2003, Definition 5.1.1 and Remark 5.1.3, p. 75, for the map from a ring through its prime quotient into the residue field. The coefficientwise formula for this particular isomorphism is the pinned statement.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.residueFieldMapCAlgEquiv_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Polynomial.lean#L84 "Polynomial.residueFieldMapCAlgEquiv_algebraMap").

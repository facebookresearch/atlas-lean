# Disk covariance determinant from Blaschke derivatives

**Lemma (Peres–Virág, equation (25)).** Let $z_1,\ldots,z_n$ be pairwise distinct points of the unit disk, with $n\ge 1$. Define the $n\times n$ matrix $A$ by $A_{jk}=(1-z_j\overline{z_k})^{-1}$ for $1\le j,k\le n$, and write

$$B(z)=\prod_{j=1}^n\frac{z-z_j}{1-\overline{z_j}z}.$$

Then the determinant of $A$ is the product of the absolute values of the complex derivatives of $B$ at its zeros:

$$\det A=\prod_{k=1}^n|B'(z_k)|.$$

The Cauchy determinant formula gives the product on the right by comparison with the derivative formula in equation (24).

## Depends on

## Sources

- Y. Peres and B. Virág, *Zeros of the i.i.d. Gaussian power series: a conformally invariant determinantal process*, Acta Mathematica 194 (2005), 1–35, <https://doi.org/10.1007/BF02392515>, §3, equations (23)–(24), p. 13, and equation (25), p. 14.

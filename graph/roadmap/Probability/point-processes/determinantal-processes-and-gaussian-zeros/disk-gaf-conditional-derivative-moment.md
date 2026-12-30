# Conditional derivative moment of the disk Gaussian power series

**Lemma (Peres–Virág, equation (29)).** Let $f(z)=\sum_{m\ge 0}a_mz^m$ on the unit disk, where the $a_m$ are independent standard complex Gaussians with density $\pi^{-1}e^{-|z|^2}$ with respect to planar area. For pairwise distinct points $z_1,\ldots,z_n$ in the disk, with $n\ge 1$, let $A$ be the $n\times n$ evaluation covariance matrix with entries $A_{jk}=(1-z_j\overline{z_k})^{-1}$. Then

$$\mathbb E\left[\prod_{k=1}^n |f'(z_k)|^2\;\middle|\; f(z_1)=\cdots=f(z_n)=0\right]=\operatorname{perm}(A)(\det A)^2.$$

The expectation uses the Gaussian conditional law at the zero evaluation vector. The permanent $\operatorname{perm}(A)$ is the sum of $\prod_{j=1}^n A_{j,\sigma(j)}$ over all permutations $\sigma$ of $\{1,\ldots,n\}$.

By Corollary 13, the conditioned derivative vector has the law of the unconditioned evaluation vector with coordinate $k$ multiplied by $B'(z_k)$, where $B$ is the Blaschke product with one factor $(z-z_j)/(1-\overline{z_j}z)$ for each specified point. Fact 10 gives the permanent for the resulting evaluation moment, and equation (25) gives the squared determinant for the product of the squared derivative factors.

## Depends on

## Proof depends on

- [Blaschke-product conditioning for the disk Gaussian power series](disk-gaf-blaschke-conditioning.md)
- [Disk covariance determinant from Blaschke derivatives](disk-covariance-determinant-blaschke-derivatives.md)

## Sources

- Y. Peres and B. Virág, *Zeros of the i.i.d. Gaussian power series: a conformally invariant determinantal process*, Acta Mathematica 194 (2005), 1–35, <https://doi.org/10.1007/BF02392515>, §2, Fact 10, p. 12; §3, Corollary 13 and equations (25), (28)–(29), p. 14.

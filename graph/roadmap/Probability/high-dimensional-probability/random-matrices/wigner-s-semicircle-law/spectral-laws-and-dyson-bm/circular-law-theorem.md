# Circular law for non-Hermitian i.i.d. random matrices

Let $(X_{ij})_{i,j\ge 1}$ be an array of independent, identically distributed complex random variables on a common probability space. Assume $\mathbb E X_{11}=0$ and $\mathbb E|X_{11}|^2=1$. For each integer $n\ge 1$, set $A_n=n^{-1/2}(X_{ij})_{1\le i,j\le n}$ and let $\mu_{A_n}$ be its empirical spectral distribution, counting eigenvalues with algebraic multiplicity.

With probability one, $\mu_{A_n}$ converges weakly to the circular law

$$
  \mu_{\mathrm{circ}}(dz)=\frac{1}{\pi}\mathbf 1_{\{|z|\le 1\}}\,d^2z,
$$

where $d^2z$ denotes planar Lebesgue measure. Thus on a single event of probability one, $\int f\,d\mu_{A_n}\to\int f\,d\mu_{\mathrm{circ}}$ for every bounded continuous $f:\mathbb C\to\mathbb R$. No moment of order greater than two is assumed, and the entry law may be supported on the real line.

## Depends on

- [Empirical spectral distribution of a complex matrix](complex-matrix-empirical-spectral-distribution.md)

## Proof depends on

- [Log-determinant comparison for shifted i.i.d. matrices](shifted-iid-log-determinant-comparison.md)
- [Replacement principle for empirical spectral distributions](log-determinant-replacement-principle.md)
- [Circular law for complex Gaussian matrices](complex-ginibre-circular-law.md)

## Proof outline

On a product probability space, take an auxiliary array of independent standard complex Gaussian entries and let $G_n$ be its normalized upper-left $n\times n$ block, with the same normalization as $A_n$. Write $I_n$ for the identity matrix. At each fixed $z\in\mathbb C$, the shifted log-determinant comparison gives eventual invertibility of $A_n-zI_n$ and $G_n-zI_n$ and almost-sure convergence of their normalized log-determinant difference to zero. The determinants are jointly measurable in the sample and $z$, so Fubini's theorem gives one event of probability one on which this convergence holds for Lebesgue-almost every $z$.

The strong law gives $n^{-1}\|A_n\|_{\mathrm{HS}}^2\to 1$ and $n^{-1}\|G_n\|_{\mathrm{HS}}^2\to 1$ almost surely, where $\|C\|_{\mathrm{HS}}^2$ is the sum of squared moduli of the entries of $C$. To apply the strong law, enumerate each array by successively adjoining the entries of each larger square; the first $n^2$ terms then give the upper-left $n\times n$ block. The replacement principle now makes the two empirical spectral distributions asymptotically equal on bounded continuous tests. The Gaussian circular law gives their common limit. The resulting assertion about $A_n$ alone has probability one on the original probability space.

## Sources

- Terence Tao and Van Vu, with an appendix by Manjunath Krishnapur, *Random matrices: Universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065 ([published article](https://doi.org/10.1214/10-AOP534); [arXiv manuscript](https://arxiv.org/pdf/0807.4898)). In the manuscript, §1.12, p. 6, gives the Gaussian reduction; Corollary 1.15, p. 8, gives the stated conclusion with the deterministic shift set to zero.

## Remarks

Section, result, and page numbers above refer to the arXiv preprint of the published article.

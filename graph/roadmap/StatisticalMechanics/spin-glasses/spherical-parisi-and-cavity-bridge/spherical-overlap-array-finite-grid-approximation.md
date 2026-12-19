# Finite-grid approximation of spherical overlap arrays

Let $R=(R_{\ell,\ell'})_{\ell,\ell'\ge 1}$ be a random array whose law is invariant under simultaneous finite permutations of its row and column indices (weak exchangeability). Assume that almost surely $R$ is symmetric, every finite principal submatrix is positive semidefinite, all diagonal entries are $1$, and all entries lie in $[0,1]$. Assume also that almost surely $R$ is ultrametric: $R_{i,j}\ge\min\{R_{i,r},R_{j,r}\}$ for all distinct indices $i,j,r$. Suppose that $R$ satisfies the Ghirlanda–Guerra identities: for every integer $n\ge 2$, every bounded measurable function $f$ of the entries of $R$ with both indices at most $n$, and every bounded measurable $\psi:[0,1]\to\mathbb R$,

$$
\mathbb E[f\psi(R_{1,n+1})]=\frac{1}{n}\mathbb E[f]\,\mathbb E[\psi(R_{1,2})]+\frac{1}{n}\sum_{\ell=2}^{n}\mathbb E[f\psi(R_{1,\ell})].
$$

**Lemma (Chen, §3, p. 12, immediately before (3.7)).** For each integer $k\ge 1$, define $H_k:[0,1]\to[0,1]$ by $H_k(1)=1$ and $H_k(q)=j/k$ for $j/(k+1)\le q<(j+1)/(k+1)$, where $j=0,\ldots,k$. The rounded array $R^{(k)}=(H_k(R_{\ell,\ell'}))_{\ell,\ell'\ge 1}$ is weakly exchangeable and almost surely symmetric with unit diagonal and positive semidefinite finite principal submatrices. It satisfies the same Ghirlanda–Guerra identities, takes values in $\{0,1/k,\ldots,1\}$, and converges in finite-dimensional distribution to $R$ as $k\to\infty$.

## Sources

- W.-K. Chen, “The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models,” *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, §3, (3.5) on p. 11 and the overlap discretization immediately before (3.7) on p. 12, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580).

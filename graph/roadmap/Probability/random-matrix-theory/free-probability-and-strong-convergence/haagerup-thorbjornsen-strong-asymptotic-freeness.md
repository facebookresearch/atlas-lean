# Haagerup-Thorbjørnsen strong asymptotic freeness of GUE matrices

Independent GUE matrices converge strongly to free semicircular variables: operator norms of all noncommutative polynomials in them converge almost surely to the norms of the free limit.

**Theorem (Haagerup and Thorbjørnsen).** Let $r\ge1$ and for each $n$ let $X_1^{(n)},\dots,X_r^{(n)}$ be independent $n\times n$ GUE matrices normalized so that $E|X_{ij}|^2=1/n$, and let $(s_1,\dots,s_r)$ be a free semicircular family in a $C^*$-probability space $(\mathcal A,\tau)$ with faithful trace. Then for every $m\ge1$ and every noncommutative polynomial $P$ in $r$ variables with coefficients in $M_m(\mathbb C)$,

$$
\lim_{n\to\infty}\big\|P\big(X_1^{(n)},\dots,X_r^{(n)}\big)\big\|=\big\|P(s_1,\dots,s_r)\big\|\qquad\text{almost surely},
$$

where the norms are operator norms on $M_m(\mathbb C)\otimes M_n(\mathbb C)$ and on $M_m(\mathbb C)\otimes\mathcal A$. As a consequence, $\operatorname{Ext}(C^*_{\mathrm{red}}(F_2))$ is not a group.

## Expansion

By linearization it suffices to treat self-adjoint degree-one matrix polynomials $S_n=a_0\otimes I+\sum_ia_i\otimes X_i^{(n)}$. The key estimate is a master inequality for the matrix-valued Stieltjes transform $G_n(\lambda)=E[(\lambda-S_n)^{-1}]$, obtained by Gaussian integration by parts, showing $G_n$ satisfies the limiting operator-valued equation up to $O(n^{-2})$; this yields $E\operatorname{tr}\phi(S_n)=\tau\phi(S)+O(n^{-2})$ for smooth $\phi$ vanishing on the spectrum of $S$, and Gaussian concentration turns this into the almost sure absence of eigenvalues outside the limiting spectrum. Pages needed: the linearization trick, operator-valued semicircular systems and the master inequality.

## Depends on

- [Voiculescu's asymptotic freeness of independent GUE matrices](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/voiculescu-asymptotic-freeness-independent-gue.md)
- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)

## Proof depends on

- [Voiculescu's asymptotic freeness of independent GUE matrices](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/voiculescu-asymptotic-freeness-independent-gue.md)
- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)
- [Concentration of linear spectral statistics](../../high-dimensional-probability/wigner-s-semicircle-law/concentration-trace-lipschitz.md)
- [$C^*$-probability space](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/c-star-probability-space-and-analytic-r-transform.md)

## Sources

- U. Haagerup and S. Thorbjørnsen, A new application of random matrices: Ext(C*_red(F_2)) is not a group, Annals of Mathematics 162(2) (2005), 711-775, Theorem A, <https://doi.org/10.4007/annals.2005.162.711>

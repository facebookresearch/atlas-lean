# Comparison parameters for the unnormalized epsilon graph

Use the sampled-manifold conventions for $M,d,V,m,i_0,K,R,\mu,p,\eta,\sigma$ and the empirical norm. In this setting $M$ is also orientable and $p\in C^{2,\alpha}(M)$ for some $0<\alpha<1$, with $0<p_{\min}\le p\le p_{\max}<\infty$. Sample $X_1,\ldots,X_n$ independently from $\mu$. For bandwidth $\varepsilon$ use the unnormalized graph operator $L_\varepsilon=L^{\rm un}_{n,\varepsilon}$ and the continuum operator $\Delta_p$ given on smooth functions by

$$
L_\varepsilon u(X_i)=\frac{1}{n\varepsilon^{m+2}}\sum_{j=1}^n\eta\left(\frac{|X_i-X_j|}{\varepsilon}\right)(u(X_i)-u(X_j)),\qquad
\Delta_p f=-\frac{1}{2p}\operatorname{div}(p^2\nabla f).
$$

Write $\nu_\ell^\varepsilon,\nu_\ell$ for their respective eigenvalues in $L^2(\mu_n),L^2(\mu)$, starting at one in nondecreasing order with multiplicity.

The comparison parameters $\varepsilon,s,\theta>0$ are taken sufficiently small, with

$$
2\varepsilon<\min\{1,i_0,K^{-1/2},R/2\},\qquad n^{-1/m}<s\le\varepsilon/4,\qquad C_0(\theta+s)\le p_{\min}/2.
$$

Here $s$ denotes the auxiliary transport scale, not the transport distance from $\mu$ to $\mu_n$; $C_0$ is the constant in the auxiliary density error bound. For $1\le\ell\le n$ put

$$
E_\ell=\varepsilon(1+\sqrt{\nu_\ell})+s/\varepsilon+\theta.
$$

## Depends on

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)
- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](../geometric-graph-laplacians.md)

## Proof depends on

None.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=4), §2, pp. 4–5, §2.2.1, p. 7, (2.1)–(2.4), (2.13)–(2.14), Assumption 2.3, Theorem 2.4(2), p. 8, and Proposition 2.11, pp. 13–14.

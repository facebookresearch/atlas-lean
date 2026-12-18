# Empirical eigenvector rates for epsilon graphs

Use the epsilon graph comparison parameters. Fix $1\le\ell\le n$ and assume $E_\ell\nu_\ell\le c_\ell$ for a sufficiently small positive constant. With probability at least $1-Cn\exp(-cn\theta^2s^m)$, for every $L_\varepsilon$ eigenvector $u$ of eigenvalue $\nu_\ell^\varepsilon$ normalized by $\|u\|_n=1$, there is a $\Delta_p$ eigenfunction $f$ of eigenvalue $\nu_\ell$ with $\|f\|=1$ satisfying

$$
\|u-f|_{\{X_1,\ldots,X_n\}}\|_n\le \sqrt{C_\ell(s/\varepsilon+\varepsilon+\theta)}+C_\ell s.
$$

With probability at least $1-Cn\exp(-cn\theta^2s^m)-Cn\exp(-cn\varepsilon^{m+4})$, every such $u$ admits such an $f$ with

$$
\|u-f|_{\{X_1,\ldots,X_n\}}\|_n\le C_\ell\varepsilon.
$$

The positive constants may change between estimates and are independent of $n,\varepsilon,s,\theta$. In the linear estimate $C_\ell$ depends on the $C^3$ bounds for unit eigenfunctions and inversely on the distance $\min_{\nu_j\ne\nu_\ell}|\nu_j-\nu_\ell|$ to the other distinct eigenvalues.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)

## Proof depends on

- [Variational eigenvalue bound with an auxiliary density](variational-eigenvalue-bound-with-an-auxiliary-density.md)
- [Uniform consistency of the epsilon graph at the sample points](uniform-consistency-at-the-sample-points.md)

## Expansion

Isolate the full cluster with the variational eigenvalue bounds. For the first estimate expand the energy excess on its orthogonal complement. For the second, project the consistency residual there and control the Gram matrix of the restricted continuum basis before matching orthonormal bases.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=10), §2.3, Theorem 2.6(1)–(2) and Remark 2.7, pp. 10–11; §4.1, pp. 27–29.

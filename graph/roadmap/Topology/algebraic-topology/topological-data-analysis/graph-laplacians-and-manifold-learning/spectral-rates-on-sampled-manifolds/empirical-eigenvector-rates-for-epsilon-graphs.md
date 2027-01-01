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

- [Transport from an auxiliary sampling density](transport-from-an-auxiliary-sampling-density.md)
- [Kernel of the weighted Laplacian on a connected network](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/weighted-laplacian-mul-vec-eq-zero-iff-o.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Variational eigenvalue bound with an auxiliary density](variational-eigenvalue-bound-with-an-auxiliary-density.md)
- [Uniform sample-point consistency via conditional Bernstein bounds](uniform-sample-point-consistency-via-conditional-bernstein-bounds.md)

## Expansion

Treat the zero mode by connectivity on the transport event. For positive eigenvalues isolate whole clusters around $\sigma\nu_\ell$, including their neighboring gaps. For the first estimate work upwards by distinct eigenvalues. Control projections onto all lower clusters by near orthogonality of cell averages and the previously matched bases before bounding the upper projection by energy. For the linear estimate apply consistency simultaneously to a fixed orthonormal continuum basis and control its empirical Gram matrix. Project and orthonormalize the restrictions, and pass the residual bound to arbitrary unit combinations, including those chosen after observing the sample.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=10), §2.3, Theorem 2.6(1)–(2) and Remark 2.7, pp. 10–11; §4.1, pp. 27–29, (4.12)–(4.15), for the projection argument and the first positive cluster in the energy estimate.

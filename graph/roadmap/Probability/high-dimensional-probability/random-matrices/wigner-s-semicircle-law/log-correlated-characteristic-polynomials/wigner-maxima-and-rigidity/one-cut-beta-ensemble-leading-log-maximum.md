# Leading bulk log-characteristic maximum for one-cut beta-ensembles

Fix $\beta>0$. In each dimension $N$ used in the limit, put $\Delta_N=\{\lambda\in\mathbb R^N:\lambda_1\le\cdots\le\lambda_N\}$. The ordered eigenvalues have the probability density on $\Delta_N$ given by

$$
\frac{1}{Z_{N,\beta,V}}\prod_{i<j}|\lambda_i-\lambda_j|^\beta
\exp\left(-\frac{\beta N}{2}\sum_{j=1}^N V(\lambda_j)\right),
$$

where $Z_{N,\beta,V}$ is the integral of this weight over $\Delta_N$ and is positive and finite for the dimensions considered. The assumptions on $V$ and its equilibrium measure $\mu_V$ below are (A1)–(A4) of Bourgade–Lopatto–Zeitouni.

1. $V$ is real analytic on $\mathbb R$.
2. Either both $\liminf_{x\to\pm\infty} V(x)/(2\log|x|)>1$ and $\limsup_{x\to\pm\infty}|V'(x)|/|x|<\infty$, or there are $M_0,C,c>0$ such that $V'(x)\ge c$ and $\sup_{M_0\le y\le x} V'(y)/y\le C V(x)$ for all $x\ge M_0$, with the same conditions on $x\mapsto V(-x)$ (allowing different constants).
3. The weak limit $\mu_V$ of the expected empirical measures is supported on one interval $[A,B]$. Its continuous density is $\rho_V(E)=\pi^{-1}\sqrt{(E-A)(B-E)}\,r(E)$ on $[A,B]$ and zero outside, where $r$ is positive on $[A,B]$ and admits an analytic extension to $\mathbb C$.
4. The function $V(x)/2-\int \log|x-s|\,d\mu_V(s)$ equals a constant on $[A,B]$ and is strictly greater off that interval.

Take $L_N$ to be the [centered log-characteristic polynomial](../log-characteristic-polynomial-field.md), with centering measure $\mu_V$. With the principal log continued from above, for each $0<\kappa<(B-A)/2$ and for each component $X_N=\operatorname{Re}L_N$ or $X_N=\operatorname{Im}L_N$,

$$
\frac{\sup_{A+\kappa<E<B-\kappa} X_N(E)}{\sqrt{2/\beta}\,\log N}\xrightarrow{\mathbb P}1.
$$

The suprema are over energies other than the eigenvalues, with the upper-half-plane convention for the logarithm.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)

## Proof depends on

None.

## Expansion

Add the mesoscopic exponential-moment estimates of Theorem B.1 and Lemma B.2. Separate the near-real-axis local-law and smoothing estimates (Theorem 2.4 and §3.1) from the multiplicative-chaos lower-bound input (Proposition 3.1 and §§3.2–3.3). Include the conditional local-law and Laplace-transform estimates for the law with particles confined to a fixed interval under (A2)(ii), as used before §3.1 and in Appendix B.6, and the probability bound for removing the confinement.

## Remarks

The [unordered one-dimensional log-gas](../../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md) uses a different normalization and a stronger sufficient growth condition. See also the [loop equations for one-dimensional beta-ensembles](../../beta-ensembles-and-coulomb-gases/loop-equations-for-one-dimensional-beta-ensembles.md) for a related growth regime.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (1.9)–(1.11), assumptions (A1)–(A4), and Theorem 1.9, pp. 166–167; Theorem 2.4, p. 176; §§3.1–3.3, pp. 177–183; Theorem B.1, p. 235.

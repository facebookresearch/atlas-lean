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


- [Bulk asymptotics of the one-cut logarithmic covariance kernel](one-cut-bulk-log-covariance-kernel.md)
- [Uniform bound on the one-cut log-transform shift](one-cut-bulk-log-transform-shift.md)
- [Deterministic lift of the real log maximum to height one over N](bulk-real-log-microscopic-lift.md)
- [Upper-half-plane Poisson formula for a logarithmic factor](poisson-formula-logarithmic-factor.md)

## Expansion

Add the joint mesoscopic exponential-moment estimate of Theorem B.1 and its loop-equation and tilted-measure inputs. The covariance-kernel and shift bounds of Lemma B.2 are separate inputs. For the upper bound, separate the unconditional near-real-axis local law under (A2)(i) in Theorem 2.4 from the mesh and vertical smoothing estimates of §3.1, and record the use of Theorem B.1 in the smoothed tail bound. The deterministic real-part lift (3.1) is a separate input; the imaginary-part smoothing and upper bound in §3.2 require their own estimates. For the lower bound, record the rigidity estimates that control the off-bulk Poisson integral and transfer the smoothed maximum back to the real axis, separately from the subcritical multiplicative-chaos convergence of Proposition 3.1 and its high-point implication in §3.3 for both components. Under (A2)(ii), add the Stieltjes-transform moment bound conditional on all particles lying in the fixed interval $[A-\delta,B+\delta]$, the conditional Laplace-transform estimate with its cutoff agreeing on $[A-\delta/2,B+\delta/2]$, and the unconditional $o(1)$ bound for a particle leaving the smaller interval that permits removal of the confinement, as described before §3.1 and in §B.6.

## Remarks

The [unordered one-dimensional log-gas](../../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md) uses a different normalization and a stronger sufficient growth condition. See also the [loop equations for one-dimensional beta-ensembles](../../beta-ensembles-and-coulomb-gases/loop-equations-for-one-dimensional-beta-ensembles.md) for a related growth regime.

## Sources


- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (1.9)–(1.11), assumptions (A1)–(A4), and Theorem 1.9, pp. 166–167; Theorem 2.4, p. 176; §§3.1–3.3, pp. 177–183; Theorem B.1, p. 235.
- P. Bourgade, P. Lopatto, and O. Zeitouni, Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices, Geom. Funct. Anal. 35 (2025), 161–253, doi:10.1007/s00039-025-00701-5; arXiv:2312.13335v2, Lemma B.2.


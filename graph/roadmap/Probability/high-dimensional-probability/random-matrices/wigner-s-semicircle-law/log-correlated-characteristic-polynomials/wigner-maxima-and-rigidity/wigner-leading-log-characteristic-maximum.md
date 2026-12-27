# Leading bulk maximum of Wigner log-characteristic polynomials

Let $H_N$ be a [Wigner family with subexponential entry tails](subexponential-wigner-matrix-family.md), with $\beta=1$ for real symmetric matrices and $\beta=2$ for complex Hermitian matrices. Use the [centered log-characteristic polynomial](../log-characteristic-polynomial-field.md) $L_N$ with deterministic centering measure $\rho_{\mathrm{sc}}(x)\,dx$ and the principal logarithm continued from the upper half-plane. The suprema are over noneigenvalue energies in the indicated open bulk interval. For every $0<\kappa<2$,

$$
\frac{\sup_{|E|<2-\kappa}\operatorname{Re}L_N(E)}{\sqrt{2/\beta}\,\log N}\xrightarrow{\mathbb P}1,
\qquad
\frac{\sup_{|E|<2-\kappa}\operatorname{Im}L_N(E)}{\sqrt{2/\beta}\,\log N}\xrightarrow{\mathbb P}1.
$$

Each assertion means that for every $\varepsilon>0$ the probability of the displayed ratio lying in $[1-\varepsilon,1+\varepsilon]$ is $1-o(1)$ as $N\to\infty$.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)
- [Semicircle distribution defined by its density](../../semicircle-real.md)

## Proof depends on

- [Leading bulk log-characteristic maximum for one-cut beta-ensembles](one-cut-beta-ensemble-leading-log-maximum.md)
- [Microscopic-height relaxation of Wigner log-characteristic polynomials](wigner-log-characteristic-microscopic-relaxation.md)
- [A weakly Gaussian-divisible Wigner family matching entry moments](wigner-weak-gaussian-moment-matching.md)
- [Entry-moment comparison of smoothed Wigner log-characteristic maxima](wigner-moment-comparison-of-log-maxima.md)
- [Sharp constant for maximal bulk eigenvalue deviations of Wigner matrices](wigner-sharp-bulk-eigenvalue-rigidity.md)

## Expansion

- Prove that for real symmetric $H_N$ and fixed $\kappa>0$ there are absolute constants $C_1,C_2$ and a set $J\subseteq[-2+\kappa,2-\kappa]$ with $|J|\le C_2N$ such that, deterministically, $\sup_{|E|<2-\kappa}\operatorname{Re}L_N(E)\le\sup_{E\in J}\operatorname{Re}L_N(E+i/N)+C_1$ (used without proof in Bourgade, Lopatto and Zeitouni, 2025, §6.1, (6.3), p. 212, citing G. Lambert and E. Paquette, *The law of large numbers for the maximum of almost Gaussian log-correlated fields coming from random matrices*, Probab. Theory Related Fields 173 (2019), 157–209, Corollary 5.4).
- Prove that for every $\varepsilon>0$, $\mathbb P\bigl((\log N)^{-1}\sup_{z\in J+i/N}\operatorname{Re}L^{\mathrm{GOE}}_N(z)>\sqrt2+\varepsilon/2\bigr)=o(1)$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, (6.6), p. 212).
- Define $\eta_0=(\log N)^{1000}/N$ and $I=[-2+2\kappa,2-2\kappa]\cap N^{-1}\mathbb Z$ (Bourgade, Lopatto and Zeitouni, 2025, (3.6) and §6.2, pp. 178 and 212).
- Prove that $\mathbb P\bigl(\sup_{z\in I+i\eta_0}\operatorname{Re}L_N(z)\le\sup_{E\in[-2+\kappa,2-2\kappa]}\operatorname{Re}L_N(E)+1\bigr)=1-o(1)$ for real symmetric $H_N$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, (6.7), p. 212).
- Prove that for every $\varepsilon>0$, $\mathbb P\bigl((\log N)^{-1}\max_{z\in[-2+2\kappa,2-2\kappa]+i\eta_0}\operatorname{Re}L^{\mathrm{GOE}}_N(z)\le\sqrt2-\varepsilon/4\bigr)=o(1)$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, (6.11), p. 213).
- Prove that $\mathbb P\bigl(\exists z,w\in[-2+2\kappa,2-2\kappa]+i\eta_0:|z-w|<1/N,\ |L^{\mathrm{GOE}}_N(z)-L^{\mathrm{GOE}}_N(w)|>(\log N)^{9/10}\bigr)=o(1)$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, (6.12), p. 213).
- Prove that for every $\varepsilon>0$, $\mathbb P\bigl((\log N)^{-1}\sup_{z\in I+i\eta_0}\operatorname{Re}L^{\mathrm{GOE}}_N(z)<\sqrt2-\varepsilon/2\bigr)=o(1)$ (Bourgade, Lopatto and Zeitouni, 2025, (6.10), p. 213).
- Prove that for integers $k\in[0,N-1]$, $n\ge0$ and real $M\in[n,n+1]$ with $n+2<k<N-(n+2)$, and for $E\in[\gamma_k,\gamma_{k+1})$, the bound $\lambda_{k-n-2}-\gamma_{k-n-2}>\gamma_{k+1}-\gamma_{k-n-2}$ implies $\operatorname{Im}L_N(E)>\pi M$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, Remark 3.2, (3.28), p. 184).
- Prove that for $k,n,M,E$ as in the previous step, the bound $\lambda_{k+n+2}-\gamma_{k+n+2}<\gamma_k-\gamma_{k+n+2}$ implies $\operatorname{Im}L_N(E)<\pi M$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, Remark 3.2, (3.28), p. 184).

For the real symmetric case, record the real-axis comparisons (6.3) and (6.7), with their respective grid heights $N^{-1}$ and $(\log N)^{1000}/N$, and the Gaussian benchmarks on those positive-height grids in (6.6) and (6.10)–(6.12). The real-axis log-gas result alone is not the benchmark at those heights. Link the passage between the imaginary-part counting fluctuation and the bulk quantile displacement in §3.4 and Remark 3.2.

For the Hermitian case, add the corresponding microscopic relaxation for the $\beta=2$ Dyson dynamics with a GUE comparison, the weak Gaussian matching with joint mixed real/imaginary entry moments, and the Hermitian entry-replacement estimate for the smoothed log-determinant. Include the GUE positive-height grid estimates. The linked real-symmetric inputs do not state these Hermitian variants; see Remark 1.13.

## Remarks

For context, see the [Fyodorov–Hiary–Keating maximum conjecture](../fyodorov-hiary-keating-maximum-conjecture.md) and the [Hermitian Wigner and beta-ensemble log-correlated field limit](../gue-and-wigner-log-characteristic-polynomial-log-correlated-limit.md).

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Definition 1.1 and Theorem 1.2, pp. 163–164; §§6.1–6.3, pp. 212–214, and §3.4, pp. 183–184. Remark 1.7, p. 165, credits the earlier GUE real-part leading-order result to Lambert and Paquette.
- G. Lambert and E. Paquette, *The law of large numbers for the maximum of almost Gaussian log-correlated fields coming from random matrices*, Probab. Theory Related Fields 173 (2019), 157–209, [DOI](https://doi.org/10.1007/s00440-018-0832-2). See the authors' [arXiv:1611.08885v3](https://arxiv.org/abs/1611.08885v3), §1, Theorem 1.3, p. 3, for the leading real-part law of large numbers for regular analytic potentials, including GUE.

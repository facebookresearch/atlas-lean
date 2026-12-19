# Lower bounds and the support conditioning for the Leblé–Serfaty reference law

Fix one of the log or power-law kernels with the [confinement hypotheses](leble-serfaty-admissible-confinement.md), equilibrium density $\mu_V$ and support $\Sigma$. Let $\zeta(x)=\int g(x-y)\,d\mu_V(y)+V(x)/2-c_V$ be the nonnegative effective confinement from the equilibrium equations, with the constant $c_V$ chosen so it vanishes on $\Sigma$ up to a null set. Put $\omega=\{\zeta=0\}$ and define

$$
J_N=\int_{\mathbb R^d}\exp(-\beta N^{1-s/d}\zeta(x))\,dx.
$$

For all sufficiently large $N$, the reference law $Q_{N,\beta}$ for the ordered positions $X_N=(x_1,\ldots,x_N)$ is the product of $N$ copies of the probability density $J_N^{-1}\exp(-\beta N^{1-s/d}\zeta(x))$. Write $\bar Q_{N,\beta}$ for its pushforward by the tagged empirical field. If $A_N=\{X_N\in\Sigma^N\}$, then $Q_{N,\beta}(A_N)=(|\Sigma|/J_N)^N$ and

$$
\lim_{N\to\infty}\frac1N\log Q_{N,\beta}(A_N)=\log|\Sigma|-\log|\omega|.
$$

Conditionally on $A_N$, the $N$ positions are independent and uniform on $\Sigma$; after rescaling this is the [fixed-count model](poisson-and-fixed-count-tagged-field-bounds.md) on $N^{1/d}\Sigma$.

Let $\bar P$ be a stationary tagged target with normalized Lebesgue tag marginal on $\Sigma$ and $\int_\Sigma\mathbb E_{\bar P^x}[C(Q_1)]\,dx=1$. Here $Q_1$ is the unit cube, $C(Q_1)$ its point count, and $\bar P^x$ the conditional law at tag $x$. The unconditioned reference law satisfies the local **lower** bound

$$
\liminf_{\delta\downarrow0}\liminf_{N\to\infty}\frac1N\log \bar Q_{N,\beta}(B(\bar P,\delta))
\ge -\overline{\operatorname{ent}}[\bar P\mid\Pi^1]-(\log|\omega|-|\Sigma|+1),
$$

where balls use the weak topology and tagged entropy integrates against unnormalized $dx$. The lower bound uses the volume of the full zero set $\omega$ in its logarithmic shift. The fixed-count upper bound describes the conditional model, not an unconditional bound for arbitrary tagged targets when the zero set can extend outside the support.

## Depends on

- [Confinement hypotheses for the Leblé–Serfaty empirical-field principle](leble-serfaty-admissible-confinement.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Poisson and fixed-count bounds for tagged empirical fields](poisson-and-fixed-count-tagged-field-bounds.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §2.2, equations (2.4)–(2.7); §4.1.1, (4.1)–(4.3), lower bound only; §7.2.4, step 1 and (7.14) (p. 67).

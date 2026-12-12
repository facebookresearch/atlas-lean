# The normalized microscopic partition function of Leblé–Serfaty

Fix $\beta>0$. In the logarithmic cases take $d\in\{1,2\}$, $g(x)=-\log|x|$, and $s=0$. In the Riesz cases take $d\ge1$, $s>0$ with $\max(0,d-2)\le s<d$, and $g(x)=|x|^{-s}$. The higher-dimensional Coulomb case has $s=d-2$ and $d\ge3$.

For a confining potential $V$, use the Leblé–Serfaty partition function $Z_{N,\beta}$: integrate $\exp(-\tfrac{\beta}{2}N^{-s/d}\mathcal H_N)$ against product Lebesgue measure on $(\mathbb R^d)^N$, without a factorial. Here $\mathcal H_N$ sums $g(x_i-x_j)$ over ordered distinct indices and adds $N\sum_i V(x_i)$. Let $\mu_V$ be the equilibrium probability measure minimizing the weighted mean-field energy $\mathcal I_V$ on $\mathbb R^d$.

Define the microscopic partition function $K_{N,\beta}$ by

$$
\log K_{N,\beta}=\begin{cases}
\log Z_{N,\beta}+\dfrac{\beta}{2}N^2\mathcal I_V(\mu_V)-\dfrac{\beta}{2d}N\log N, & \text{logarithmic},\\
\log Z_{N,\beta}+\dfrac{\beta}{2}N^{2-s/d}\mathcal I_V(\mu_V), & \text{Riesz}.
\end{cases}
$$

The limit statements for this normalization use the precise hypotheses (H1)–(H5) of §2.1 in the source. These include lower semicontinuity, a lower bound, and positive $g$-capacity of the finiteness set of $V$; growth of $V/2-\log|x|$ (logarithmic) or $V$ (Riesz) to $+\infty$; Hölder regularity of the equilibrium density on its compact support $\Sigma$; the componentwise boundary and density conditions (2.1)–(2.3); and the source's regime-specific integrability condition for sufficiently large $N$. The last condition is not an assertion of integrability for every $N$.

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](../d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md), for the common Hamiltonian and normalization convention.
- [Equilibrium measure for logarithmic and Riesz gases](equilibrium-measure-for-log-and-riesz-gases.md).

## Sources

- T. Leblé and S. Serfaty, [*Large deviation principle for empirical fields of log and Riesz gases*](https://doi.org/10.1007/s00222-017-0738-0), *Invent. Math.* 210 (2017), 645–757; [authors' copy](https://math.nyu.edu/~serfaty/LDPcorrection.pdf), (1.1)–(1.3), §2.1 (H1)–(H5), and (4.6), p. 25.

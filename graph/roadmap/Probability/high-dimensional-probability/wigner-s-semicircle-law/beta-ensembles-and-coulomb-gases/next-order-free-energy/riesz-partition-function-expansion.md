# Next-order partition-function expansion for Riesz gases

Let $d\ge1$ and $s>0$ satisfy $\max(0,d-2)\le s<d$, with interaction $g(x)=|x|^{-s}$. Fix $\beta>0$ and use the Leblé–Serfaty hypotheses (H1)–(H5), partition function $Z_{N,\beta}$, equilibrium measure $\mu_V$ of density $\rho$, support $\Sigma$, and mean-field energy $\mathcal I_V(\mu_V)$. Denote by $A_\beta^{\mu_V}$ the infimum of the tagged microscopic free energy over stationary tagged laws with integrated intensity one, as in the microscopic partition-function limit. Then

$$
\log Z_{N,\beta}=-\frac{\beta}{2}N^{2-s/d}\mathcal I_V(\mu_V)-N A_\beta^{\mu_V}+N(|\Sigma|-1)+o(N).
$$

For $\gamma>0$ let $F^1_\gamma$ be the infimum, over stationary unit-intensity point processes, of $\gamma/2$ times the renormalized energy at unit background density plus the specific relative entropy against unit-intensity Poisson. In this notation the same expansion is

$$
\begin{aligned}
\log Z_{N,\beta}={}&-\frac{\beta}{2}N^{2-s/d}\mathcal I_V(\mu_V)\\
 &-N\int_\Sigma\rho(x)F^1_{\beta\rho(x)^{s/d}}\,dx-N\int_\Sigma\rho(x)\log\rho(x)\,dx+o(N).
\end{aligned}
$$

The density-weighted terms are taken as zero where $\rho$ is zero. Each remainder divided by $N$ tends to zero at fixed $\beta$ and $V$. The higher-dimensional Coulomb case has $d\ge3$ and $s=d-2$; there is no separate logarithmic $N\log N$ term in this regime.

## Depends on

- [The normalized microscopic partition function of Leblé–Serfaty](normalized-microscopic-partition-function.md)
- [Leblé–Serfaty renormalized energy in the weighted extension](weighted-extension-renormalized-energy.md)
- [Tagged empirical field and specific relative entropy of point processes](../tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Thermodynamic limit of the microscopic partition function](microscopic-partition-function-limit.md)

The scaled formula uses the homogeneity of the Riesz interaction under the intensity change and the specific-entropy transformation; the microscopic inverse temperature becomes $\beta\rho(x)^{s/d}$.

## Sources

- T. Leblé and S. Serfaty, [*Large deviation principle for empirical fields of log and Riesz gases*](https://doi.org/10.1007/s00222-017-0738-0), *Invent. Math.* 210 (2017), 645–757; [authors' copy](https://math.nyu.edu/~serfaty/LDPcorrection.pdf), Corollary 1.1, (1.10) and the displayed Riesz formula after (1.11), p. 5, with footnote 3 and (1.12) for the unit-density functional.

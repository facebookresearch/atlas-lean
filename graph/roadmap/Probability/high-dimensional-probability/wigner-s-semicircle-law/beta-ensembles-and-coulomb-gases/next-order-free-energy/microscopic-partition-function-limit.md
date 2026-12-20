# Thermodynamic limit of the microscopic partition function

Fix inverse temperature $\beta>0$ in either the logarithmic or the Riesz regime. Let $V$ and $\mu_V$ satisfy Leblé–Serfaty's hypotheses (H1)–(H5), and write $\Sigma$ for the support of the equilibrium measure and $|\Sigma|$ for its Lebesgue measure. Use the microscopic partition function $K_{N,\beta}$ obtained from $Z_{N,\beta}$ by the normalization (4.6).

Let $\mathcal A$ consist of tagged point-process laws with normalized Lebesgue first marginal on $\Sigma$, stationary disintegrations $\bar P^x$, and integrated intensity $\int_\Sigma \mathbb E_{\bar P^x}[\mathrm{Num}_1]\,dx=1$, where $\mathrm{Num}_1$ counts points in a unit cube. Write $\rho$ for the density of $\mu_V$, $\Pi^1$ for the unit-intensity Poisson law, and $\widetilde{\mathbb W}(P,m)$ for the weighted-extension renormalized energy of a point-process law at background $m$. The tagged free energy is

$$
\overline{\mathcal F}^{\mu_V}_\beta(\bar P)=\frac{\beta}{2}\int_\Sigma\widetilde{\mathbb W}(\bar P^x,\rho(x))\,dx+\int_\Sigma\operatorname{ent}[\bar P^x\mid\Pi^1] \,dx,
$$

where $\operatorname{ent}$ is specific relative entropy. Both integrals use unnormalized Lebesgue measure $dx$, not $dx/|\Sigma|$. Let $A_\beta^{\mu_V}=\inf_{\bar P\in\mathcal A}\overline{\mathcal F}^{\mu_V}_\beta(\bar P)$. Then

$$
\lim_{N\to\infty} N^{-1}\log K_{N,\beta}=|\Sigma|-1-A_\beta^{\mu_V}.
$$

The mass normalization is the one in the bounds on the **unnormalized** tagged-field masses. A statement of the large deviation principle for the probability laws alone does not retain this constant.

## Depends on

- [The normalized microscopic partition function of Leblé–Serfaty](normalized-microscopic-partition-function.md)
- [Tagged empirical field and specific relative entropy of point processes](../tagged-empirical-field-and-specific-relative-entropy.md)
- [Equilibrium measure for logarithmic and Riesz gases](equilibrium-measure-for-log-and-riesz-gases.md)
- [Leblé–Serfaty renormalized energy in the weighted extension](weighted-extension-renormalized-energy.md)

## Proof depends on

- [Leblé–Serfaty large deviation principle for Coulomb and Riesz gases](../leble-serfaty-ldp-for-coulomb-gases.md), specifically the matching bounds (4.11) on unnormalized tagged empirical-field masses from its proof, applied to the entire space.

## Sources

- T. Leblé and S. Serfaty, [*Large deviation principle for empirical fields of log and Riesz gases*](https://doi.org/10.1007/s00222-017-0738-0), *Invent. Math.* 210 (2017), 645–757; [authors' copy](https://math.nyu.edu/~serfaty/LDPcorrection.pdf), §2.6.3 (stationarity and mass-one intensity convention), (1.8), §§2.7.4 and 2.8, (2.29), and §4.2, Steps 2–3, (4.11)–(4.12), p. 26.

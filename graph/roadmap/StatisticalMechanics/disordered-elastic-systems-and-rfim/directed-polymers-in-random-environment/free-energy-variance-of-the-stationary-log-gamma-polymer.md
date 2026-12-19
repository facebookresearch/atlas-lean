# Free-energy variance of the stationary log-gamma polymer

Along the characteristic direction, the variance of the free energy of the log-gamma polymer with stationary boundary weights is of exact order $N^{2/3}$: the free-energy fluctuation exponent is $\chi = 1/3$.

Let $0 < \theta < \mu$ and take the [log-gamma polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md), with partition functions $Z_{m,n}$ of the up-right paths from $(0,0)$ to $(m,n)$. Let $\Psi_1$ be the trigamma function, $\Psi_1(s) = \frac{d^2}{ds^2} \log \Gamma(s)$. Fix a constant $\gamma > 0$, and for a scaling parameter $N \ge 1$ let the endpoint $(m, n) \in \mathbb{Z}_+^2$ lie within $\gamma N^{2/3}$ of the characteristic direction:

$$
|m - N \Psi_1(\mu - \theta)| \le \gamma N^{2/3} \qquad\text{and}\qquad |n - N \Psi_1(\theta)| \le \gamma N^{2/3} .
$$

**Theorem (Seppäläinen, 2012).** There are constants $0 < C_1, C_2 < \infty$ and $N_0$, depending on $\theta$, $\mu$ and $\gamma$, such that for all such $(m, n)$,

$$
\operatorname{Var}(\log Z_{m,n}) \;\le\; C_2 N^{2/3} \quad\text{for } N \ge 1, \qquad \operatorname{Var}(\log Z_{m,n}) \;\ge\; C_1 N^{2/3} \quad\text{for } N \ge N_0 .
$$

The constant $C_2$ can be taken the same for all $(\theta, \mu, \gamma)$ in a compact set. The source states both bounds for $N \ge 1$; its proof (Corollary 5.6) gives the lower bound for large enough $N$. The published proof of the lower bound has an error, which the author's corrected version (arXiv:0911.2446v4, Introduction and Lemma 5.4) and the erratum (p. 2056) correct. In the source's terms, this proves the conjectured value $\chi = 1/3$ for the exponent of the fluctuations of $\log Z$ in the model with boundary, along the characteristic direction.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the weights and the partition functions $Z_{m,n}$

## Proof depends on

- [Burke property of the log-gamma polymer](burke-property-of-the-log-gamma-polymer.md): stationarity of the partition-function ratios
- [Variance and exit-point identity for the log-gamma polymer](variance-and-exit-point-identity-for-the-log-gamma-polymer.md): reduces the variance bounds to bounds on the exit point from the axes
- [Exit-point bounds for the stationary log-gamma polymer](exit-point-bounds-for-the-stationary-log-gamma-polymer.md): the exit-point tails, which bound the mean exit point (the source's (4.32)), and the absence of short exits

## Background

- [Elastic manifold roughness and Flory scaling exponents](../elastic-interfaces-and-imry-ma/elastic-manifold-roughness-and-flory-exponents.md): the roughness exponent and the free-energy fluctuation exponent, called $\zeta$ and $\chi$ here
- [1:2:3 scaling invariance of the KPZ fixed point](../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/kpz-fixed-point-123-scaling-invariance.md): continuum 1:2:3 scaling invariance of the KPZ fixed point
- [Wiener chaos series of the multiplicative SHE started from a point](../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/she-chaos-series-from-a-point.md): continuum directed polymer partition function via the multiplicative SHE Wiener chaos series

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §1 and §2, (2.6), Theorem 2.1, (4.33) and Corollary 5.6, proved in §4–§5; numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), whose Corollary 5.6, Lemma 5.5 and (7.5) are Corollary 5.5, Lemma 5.4 and (7.6) of the published article, [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
- T. Seppäläinen, "Erratum to 'Scaling for a one-dimensional directed polymer with boundary conditions'", *The Annals of Probability* 45 (2017), 2056–2058, [doi:10.1214/16-AOP1096](https://doi.org/10.1214/16-AOP1096).

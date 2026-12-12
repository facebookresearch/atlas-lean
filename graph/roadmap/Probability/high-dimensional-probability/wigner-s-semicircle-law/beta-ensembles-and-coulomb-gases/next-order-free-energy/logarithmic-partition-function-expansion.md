# Next-order partition-function expansion for logarithmic gases

In dimension $d\in\{1,2\}$ with interaction $g(x)=-\log|x|$, let $\beta>0$ and use the Leblé–Serfaty hypotheses (H1)–(H5), with partition function $Z_{N,\beta}$, equilibrium measure $\mu_V$ of density $\rho$, support $\Sigma$, and mean-field energy $\mathcal I_V(\mu_V)$. Let $A_\beta^{\mu_V}$ be the infimum of the tagged microscopic free energy over the stationary tagged laws with integrated intensity one, as in the microscopic partition-function limit. Then

$$
\log Z_{N,\beta}=-\frac{\beta}{2}N^2\mathcal I_V(\mu_V)+\frac{\beta}{2d}N\log N-N A_\beta^{\mu_V}+N(|\Sigma|-1)+o(N).
$$

Equivalently, there is a constant $C(\beta,d)$ independent of $V$ with

$$
\begin{aligned}
\log Z_{N,\beta}={}&-\frac{\beta}{2}N^2\mathcal I_V(\mu_V)+\frac{\beta}{2d}N\log N-N C(\beta,d)\\
 &-N\left(1-\frac{\beta}{2d}\right)\int_\Sigma\rho(x)\log\rho(x)\,dx+o(N).
\end{aligned}
$$

Here $0\log 0=0$, and each remainder divided by $N$ tends to zero at fixed $\beta$ and $V$. The density term vanishes at $\beta=2$ for $d=1$ and at $\beta=4$ for $d=2$.

## Depends on

- [The normalized microscopic partition function of Leblé–Serfaty](normalized-microscopic-partition-function.md)
- [Tagged empirical field and specific relative entropy of point processes](../tagged-empirical-field-and-specific-relative-entropy.md)
- [Leblé–Serfaty renormalized energy in the weighted extension](weighted-extension-renormalized-energy.md)

## Proof depends on

- [Thermodynamic limit of the microscopic partition function](microscopic-partition-function-limit.md)

The scaled form uses the log-energy and specific-entropy scaling identities (4.13)–(4.14) and the resulting variational identity (4.17), not a temperature change depending on the density.

## Sources

- T. Leblé and S. Serfaty, [*Large deviation principle for empirical fields of log and Riesz gases*](https://doi.org/10.1007/s00222-017-0738-0), *Invent. Math.* 210 (2017), 645–757; [authors' copy](https://math.nyu.edu/~serfaty/LDPcorrection.pdf), Corollary 1.1, (1.9) and (1.11), p. 5; §4.3, Lemma 4.4 and (4.17), pp. 26–27.

# Kurtz's diffusion approximation for density-dependent chains

Let $X^N$ be the density-dependent chains of [Kurtz's law of large numbers](kurtz-law-of-large-numbers-for-density-dependent.md), with finitely many jump directions $l\in\Lambda\subset\mathbb Z^d$, bounded rates $\beta_l$ and globally Lipschitz drift $F(x)=\sum_ll\,\beta_l(x)$, constructed from independent unit Poisson processes $Y_l$ as in the [random time-change representation](poisson-clock-construction-on-the-lattice.md). Let $x$ solve $\dot x=F(x)$, $x(0)=x_0$. Assume in addition:

- each $\beta_l$ is continuously differentiable with bounded derivatives, so that $F$ is $C^1$ with Jacobian $DF$;
- the initial fluctuations converge: $\sqrt N(X^N_0-x_0)\to V_0$ in distribution;
- $X^N_0$ is independent of $(Y_l)_l$.

Put $G(x)=\sum_{l\in\Lambda}l\,l^{\mathsf T}\beta_l(x)$, a positive semidefinite matrix, and let $W$ be a standard $d$-dimensional Brownian motion independent of $V_0$. Then, for every $T>0$,

$$\sqrt N\bigl(X^N-x\bigr)\Longrightarrow V\qquad\text{in distribution in }D([0,T],\mathbb R^d),$$

where $V$ is the unique solution of the linear stochastic differential equation

$$dV_t=DF(x(t))\,V_t\,dt+G(x(t))^{1/2}\,dW_t,\qquad V(0)=V_0 .$$

The limit $V$ is Gaussian when $V_0$ is Gaussian or deterministic; in general it is conditionally Gaussian given $V_0$. Convergence $X^N_0\to x_0$ alone is not sufficient: with all rates zero and $X^N_0=\lfloor N^{3/4}\rfloor/N$, one has $X^N_0\to0$ but $\sqrt N\,X^N_0\to\infty$, and $\sqrt N(X^N-x)$ has no limit. With the deterministic start $X^N_0=\lfloor Nx_0\rfloor/N$ (coordinatewise), $V_0=0$ and the limit is a centred Gaussian process.

## Depends on

- [Kurtz's law of large numbers for density-dependent chains](kurtz-law-of-large-numbers-for-density-dependent.md)
- [Random time-change representation of density-dependent chains](poisson-clock-construction-on-the-lattice.md)

## Proof depends on

- [Functional central limit theorem for the unit Poisson process](../../point-processes/poisson-processes/functional-clt-for-the-unit-poisson-process.md)
- [The solution map for the linear noise equation](linear-noise-solution-map.md)
- [The linear noise equation](linear-noise-sde.md)
- [Kurtz's law of large numbers for density-dependent chains](kurtz-law-of-large-numbers-for-density-dependent.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Converging together in a pseudo-emetric space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)
- [The J1 distance is at most the uniform distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/edist-le-i-sup-edist.md)
- [Continuous mapping theorem](../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md), for the composition with the time changes and for the solution map of the linear noise equation

## Sources

- T. G. Kurtz, *Approximation of Population Processes*, CBMS-NSF Regional Conference Series in Applied Mathematics 36, SIAM (1981), <https://books.google.com/books?id=DOl9i1uN6QEC>, diffusion approximation (statement and proof).

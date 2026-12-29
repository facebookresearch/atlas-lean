# Konno-Shiga: one-dimensional super-Brownian motion has a density solving an SPDE

In one dimension, super-Brownian motion has a continuous density that solves a stochastic heat equation with square-root multiplicative white noise.

**Theorem (Konno–Shiga).** Let $X$ be super-Brownian motion on $\mathbb R$ with branching rate $\gamma>0$ started at a finite measure $\mu$. Then almost surely, for every $t>0$, $X_t$ is absolutely continuous with respect to Lebesgue measure, with a density $u(t,x)$ that is jointly continuous on $(0,\infty)\times\mathbb R$. The density is a weak solution of the stochastic partial differential equation

$$\partial_tu=\tfrac12\partial_x^2u+\sqrt{\gamma\,u}\,\dot W,$$

with $\dot W$ a space-time white noise, meaning that for every $\phi\in C_c^\infty(\mathbb R)$ the process $\langle u(t,\cdot),\phi\rangle-\langle\mu,\phi\rangle-\tfrac12\int_0^t\langle u(s,\cdot),\phi''\rangle ds$ equals $\int_0^t\int\phi(x)\sqrt{\gamma u(s,x)}\,W(ds,dx)$; weak solutions with these initial data are unique in law. In dimensions $d\ge2$, $X_t$ is almost surely singular with respect to Lebesgue measure for every $t>0$.

## Depends on

- [Super-Brownian motion as the scaling limit of branching Brownian particle systems](super-brownian-motion-scaling-limit.md): the spatial log-Laplace characterization and branching rate convention.
- [Space-time white noise](../../stochastic-processes/stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)
- [The Walsh stochastic integral against space-time white noise](../../stochastic-processes/stochastic-heat-equation-and-kpz/walsh-stochastic-integral.md)

## Proof depends on

- [Martingale problems](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [The heat kernel solves the heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [Sharp space-time increment bound for the one-dimensional heat kernel](sharp-space-time-increments-of-the-heat-kernel.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)
- [Kolmogorov continuous-modification theorem for real-valued processes](../../stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/exists-continuous-modification.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Lévy's characterization of multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../stochastic-calculus/it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Uniqueness for martingale problems on a metric space by duality](../../markov-chains/martingale-problems/uniqueness-for-martingale-problems-on-a-metric-space-by-duality.md)

## Expansion

Remaining inputs are the super-Brownian martingale problem and its orthogonal
martingale measure, the Green function representation, moment bounds for the
smoothed densities, the white-noise representation of the martingale measure,
spatial log-Laplace duality and the singularity theorem in dimensions $d\ge 2$.

## Sources

- N. Konno and T. Shiga, Stochastic partial differential equations for some measure-valued diffusions, Probability Theory and Related Fields 79 (1988), 201-225, <https://doi.org/10.1007/BF00320919>.

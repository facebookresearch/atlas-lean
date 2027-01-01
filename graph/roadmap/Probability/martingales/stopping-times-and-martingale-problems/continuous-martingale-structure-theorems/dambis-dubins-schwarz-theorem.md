# Dambis-Dubins-Schwarz theorem

Every continuous local martingale started at zero is a Brownian motion, possibly on an enlarged space, run with the clock given by its quadratic variation.

**Theorem (Dambis–Dubins–Schwarz).** Let $M$ be a continuous local martingale on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),\Pr)$ satisfying the usual conditions, with $M_0=0$ and $\langle M\rangle_\infty=\infty$ almost surely. For $s\ge0$ let $T_s=\inf\{t\ge0:\langle M\rangle_t>s\}$. Then $\beta_s=M_{T_s}$ is an $(\mathcal F_{T_s})_{s\ge0}$-Brownian motion and $M_t=\beta_{\langle M\rangle_t}$ for all $t\ge0$ almost surely. Without the assumption $\langle M\rangle_\infty=\infty$, only the representation is claimed: some enlarged probability space carries a Brownian motion $\beta$ with $M_t=\beta_{\langle M\rangle_t}$ for all $t\ge0$. The formula $\beta_s=M_{T_s}$ then holds only for $s<\langle M\rangle_\infty$, where $T_s$ is finite; for $M=0$ every $T_s$ is infinite.

## Expansion

Show that the time-changed process is continuous, using that M is constant on intervals where its quadratic variation is constant. Prove that beta and beta^2 - s are local martingales for the time-changed filtration by optional stopping at the stopping times T_s. Apply Levy's characterization to conclude beta is a Brownian motion. For finite total quadratic variation, glue an independent Brownian motion after the terminal value.

## Depends on

- [Quadratic variation of continuous local martingales](../../quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Filtrations and stopping times](../filtrations-and-stopping-times.md)

## Proof depends on

- [Lévy's characterization of multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Optional stopping for right-continuous martingales](../optional-stopping-right-continuous.md)

## Sources

- L. E. Dubins and G. Schwarz, On continuous martingales, Proceedings of the National Academy of Sciences of the USA 53 (1965), 913-916, <https://doi.org/10.1073/pnas.53.5.913>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter V, Theorem 1.6, <https://doi.org/10.1007/978-3-662-06400-9>.

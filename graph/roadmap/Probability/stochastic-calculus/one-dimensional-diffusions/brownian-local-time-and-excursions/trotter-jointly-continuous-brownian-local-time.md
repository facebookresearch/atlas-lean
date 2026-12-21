# Trotter's theorem on joint continuity of Brownian local time

The family of Brownian local times $(L_t^a)_{t \ge 0, a \in \mathbb{R}}$ defined by Tanaka's formula admits a modification that is almost surely jointly continuous in $(t, a) \in [0, \infty) \times \mathbb{R}$ and locally Hölder of any order $< 1/2$ in $a$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion on a filtered probability space satisfying the usual conditions, and for each fixed level $a \in \mathbb{R}$ let $L_t^a$ be its Tanaka local time. Then there exists a jointly measurable modification $\tilde{L}(t, a, \omega) \ge 0$ (denoted again by $L_t^a$) such that almost surely:

1. $(t, a) \mapsto L_t^a$ is jointly continuous on $[0, \infty) \times \mathbb{R}$;
2. for every $a \in \mathbb{R}$, $t \mapsto L_t^a$ is nondecreasing, $L_0^a = 0$, and $\int_0^\infty \mathbf{1}_{\{B_s \ne a\}}\, dL_s^a = 0$;
3. for every $T > 0$ and $\gamma \in (0, 1/2)$, $a \mapsto \sup_{0 \le t \le T} |L_t^a|$ has compact support and $(t, a) \mapsto L_t^a$ is locally $\gamma$-Hölder continuous in $a$.

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VI, Section 1, Theorem 1.7 (p. 225).
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 9, Theorem 9.4.
- H. F. Trotter, *A property of Brownian motion paths*, Illinois J. Math. 2 (1958), 425–433, [Project Euclid](https://doi.org/10.1215/ijm/1255454547).

# Ito's martingale representation theorem

Every local martingale of the Brownian filtration is its initial value plus a stochastic integral against the Brownian motion, so it has a version with continuous paths.

**Theorem (Itô martingale representation).** Let $B$ be a $d$-dimensional Brownian motion and $(\mathcal F_t)$ the augmentation of its natural filtration. Then every $(\mathcal F_t)$-local martingale $M$ has a continuous version, and there is a unique (up to $dt\otimes d\Pr$-null sets) predictable process $H=(H^1,\dots,H^d)$ with $\int_0^t|H_s|^2\,ds<\infty$ for all $t$ almost surely such that

$$M_t=M_0+\sum_{i=1}^d\int_0^tH^i_s\,dB^i_s\qquad(t\ge0).$$

In particular, every $F\in L^2(\Omega,\mathcal F_T,\Pr)$ has the form $F=\mathbb E[F]+\sum_i\int_0^TH^i_s\,dB^i_s$ with $\mathbb E\int_0^T|H_s|^2\,ds<\infty$.

## Expansion

Show that stochastic exponentials of deterministic step integrands span a dense subspace of L^2 of the terminal sigma-algebra. Deduce the L^2 representation by closedness of the space of stochastic integrals under the Ito isometry. Extend to uniformly integrable martingales by approximation in L^1, using that the representing integrals are continuous, and to local martingales by localization.

## Depends on

- [Augmented Brownian filtration](../../../stochastic-calculus/backward-stochastic-differential-equations/is-augmented-brownian-filtration.md)
- [Local martingales and localization](../../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)

## Proof depends on

- [Exponential martingale for bounded integrands](../../../stochastic-calculus/it-s-formula/exponential-martingale-for-bounded-integrands.md)
- [Local martingales and localization](../../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)

## Sources

- K. Ito, Multiple Wiener integral, Journal of the Mathematical Society of Japan 3 (1951), 157-169, <https://doi.org/10.2969/jmsj/00310157>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter V, Theorem 3.4, <https://doi.org/10.1007/978-3-662-06400-9>.

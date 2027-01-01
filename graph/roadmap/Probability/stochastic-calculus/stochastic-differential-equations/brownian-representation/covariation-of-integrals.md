# Covariation of stochastic integrals

Let $M$ be a real continuous local martingale starting at zero for a filtration satisfying the usual conditions. For a real progressively measurable process $H$ write $(H\cdot M)_t=\int_0^t H_s\,dM_s$ when $\int_0^t H_s^2\,d\langle M\rangle_s<\infty$ almost surely for every finite $t\ge 0$.

Under this integrability condition, $H\cdot M$ is the unique continuous local martingale $L$ starting at zero, up to indistinguishability, such that for every real continuous local martingale $N$ starting at zero for the same filtration,

$$
\langle L,N\rangle_t=\int_0^t H_s\,d\langle M,N\rangle_s
$$

almost surely for all $t\ge 0$. If $K$ is real and progressively measurable with $\int_0^t K_s^2\,d\langle N\rangle_s<\infty$ almost surely for every finite $t\ge 0$, then almost surely for all $t\ge 0$,

$$
\langle H\cdot M,K\cdot N\rangle_t=\int_0^t H_s K_s\,d\langle M,N\rangle_s.
$$

## Depends on

- [Filtrations and progressive processes](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation and covariation](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)

## Proof depends on

- [Adapted pathwise limits of elementary integrals before augmentation](../../it-integral/adapted-pathwise-limits-of-elementary-integrals-before-augmentation.md)
- [Kunita–Watanabe inequality](../continuous-semimartingales-bdg-and-girsanov/kunita-watanabe-inequality.md)
- [A continuous local martingale with zero bracket](zero-bracket.md)

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), University of Amsterdam lecture notes, May 17, 2024, §§6.2–6.3, Lemma 6.10 and Proposition 6.11, p. 43, and Definition 6.15 and Theorem 6.16, p. 45, including (6.12) and the extension of (6.9) to local martingales.
- A. Etheridge, [*Continuous martingales and stochastic calculus*](https://www.stats.ox.ac.uk/~etheridg/ctsmartingales.pdf), University of Oxford lecture notes, March 11, 2018, §7.3, Definition 7.10 and Theorem 7.11, (42), pp. 54–55 (characterization with initial value zero).

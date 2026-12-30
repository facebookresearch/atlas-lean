# Stopping and localization of Itô integrals

Let $B$ be a standard real Brownian motion adapted to a filtration $(\mathcal F_t)$, with the process of increments after each time $s$ independent of $\mathcal F_s$. Fix $0<T<\infty$ and a real $(\mathcal F_t)$-progressive process $H$ with $\int_0^T H_s^2\,ds<\infty$ almost surely. For each integer $n\ge 1$, switch off $H$ after the first time its energy $\int_0^t H_s^2\,ds$ reaches $n$, or at $T$ if it never does. Each cutoff gives a square-integrable integrand. Almost surely, the continuous Itô integrals agree up to the earlier cutoff and eventually give the same path on all of $[0,T]$.

## Idea

The finiteness assumption concerns the energy of individual paths, not the mean energy. Each cutoff puts a fixed bound on the energy. The stopping rule for square-integrable integrands identifies two ways to obtain the same value: read the continuous integral at a stopping time bounded by $T$, or switch off the integrand after that time and read the integral at $T$.

## Statements

- [Stabilization of Itô integrals on a finite horizon](finite-horizon-localization.md)
- [Stopping a square-integrable Itô integral](stopping-rule.md)

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, Statistics 385, November 14, 2016, §§1.4–1.5, Propositions 6–7, pp. 9–10.

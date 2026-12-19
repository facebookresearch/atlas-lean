# Minimum-energy limits of noisy observations

Fix the observation system and $0<\delta\le\infty$. Let $\|f_n-f^\dagger\|_Y\le\gamma_n\to0$ and let positive weights $\alpha_n,\beta_n$ decrease to zero with both $\gamma_n^2/\alpha_n\to0$ and $\gamma_n^2/\beta_n\to0$. Put $c_n=\min(\alpha_n,\beta_n)$ and work along a subsequence with

$$
(\alpha_n/c_n,\beta_n/c_n)\to(a,b)\in[1,\infty]^2.
$$

An exact triple $u\in D$ has nonnegative narrowly continuous density slices with $K_t^*\rho_t=f^\dagger(t)$ almost everywhere. Assume one such triple has finite $aB_\delta(u)+b\|\rho\|$. An infinite coefficient means the corresponding term is zero on the zero set of its factor and $+\infty$ elsewhere.

For any choice of minimizers $u_n$ of $J_{\alpha_n,\beta_n,f_n}$, their density slices are nonnegative and narrowly continuous. There is a further subsequence converging jointly in triples and slices. Every such limit is an exact triple minimizing $aB_\delta(u)+b\|\rho\|$ among exact triples.

## Depends on

- [Time-dependent transport regularization](time-dependent-transport-regularization.md)
- [Compactness for the time-dependent objective](compactness-for-the-time-dependent-objective.md): joint convergence.
- [Zero transport energy and stationary mass](zero-transport-energy-and-stationary-mass.md): the infinite transport weight.

## Proof depends on

- [Existence for time-dependent observations](existence-for-time-dependent-observations.md)
- [Compactness for the time-dependent objective](compactness-for-the-time-dependent-objective.md): extraction with fixed comparison weights.
- [Weak convergence of time-dependent measurements](weak-convergence-of-time-dependent-measurements.md)
- [Convexity and lower semicontinuity of transport energy](convexity-and-lower-semicontinuity-of-transport-energy.md)

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), (4.23)–(4.25) and Definition 4.9, p. 2369; Theorem 4.10 and (4.26)–(4.32), pp. 2370–2371.

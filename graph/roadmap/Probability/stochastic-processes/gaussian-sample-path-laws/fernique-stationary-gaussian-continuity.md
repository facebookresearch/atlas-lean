# Fernique's continuity criterion for stationary Gaussian processes

A centered stationary Gaussian process on $\mathbb R^d$ with continuous covariance has a continuous version exactly when the Dudley entropy integral of a compact set with nonempty interior is finite, so Dudley's sufficient condition is also necessary for these processes.

**Theorem (Fernique).** Let $(X_t)_{t\in\mathbb R^d}$ be a centered stationary Gaussian process with continuous covariance, and let $\rho(s,t)=(\mathbb E|X_s-X_t|^2)^{1/2}$ be its canonical pseudometric, which depends only on $s-t$. For a compact set $K\subset\mathbb R^d$ with nonempty interior let $N(K,\rho,\varepsilon)$ be the minimal number of $\rho$-balls of radius $\varepsilon$ covering $K$. Then the following are equivalent:

1. $X$ has a version with continuous sample paths on $\mathbb R^d$;
2. $X$ has a version that is almost surely bounded on $K$;
3. $\displaystyle\int_0^{1}\sqrt{\log N(K,\rho,\varepsilon)}\,d\varepsilon<\infty$.

## Expansion

Recall the Dudley entropy bound, which gives that condition 3 implies a continuous version. Show that stationarity makes the covering numbers comparable with those defined by a translation-invariant majorizing measure, namely Haar (Lebesgue) measure. Prove the converse by Fernique's argument: a translation-invariant measure is nearly optimal in the majorizing-measure functional, and Sudakov-type minoration turns boundedness into finiteness of the entropy integral.

## Depends on

- [Canonical distance of a process](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/canonical-dist.md)
- [Dudley's entropy bound](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/integral-i-sup-le-dudley.md)

## Proof depends on

- [Dudley's entropy bound](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/integral-i-sup-le-dudley.md)
- [Sudakov minoration](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/sudakov-minoration.md)
- [Majorizing measure theorem](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/majorizing-measure.md)

## Sources

- X. Fernique, Regularite des trajectoires des fonctions aleatoires gaussiennes, Ecole d'Ete de Probabilites de Saint-Flour IV-1974, Lecture Notes in Mathematics 480, Springer (1975), 1-96, <https://doi.org/10.1007/BFb0080190>.
- M. B. Marcus and J. Rosen, Markov Processes, Gaussian Processes, and Local Times, Cambridge University Press (2006), Chapter 6, <https://doi.org/10.1017/CBO9780511617997>.
